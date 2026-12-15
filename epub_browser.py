#!/usr/bin/env python3
"""EPUB Browser - xem nhanh kho sách epub: danh sách + ảnh bìa bên trái, metadata bên phải.

Chạy không cần tham số rồi bấm "Chọn thư mục" trong app; app nhớ thư mục đã chọn lần trước.

Chỉ dùng thư viện chuẩn của Python (Pillow là tùy chọn, để tạo ảnh bìa thu nhỏ cho nhẹ).

    python epub_browser.py
    python epub_browser.py "D:/Kho_Sach"
    python epub_browser.py "D:/Kho_Sach" --port 9000 --no-browser

Lần đầu quét 14.000 file mất vài phút; kết quả được lưu cache nên các lần sau mở gần như ngay.
"""
import argparse
import hashlib
import html
import io
import json
import mimetypes
import os
import posixpath
import re
import subprocess
import sys
import threading
import webbrowser
import xml.etree.ElementTree as ET
import zipfile
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, unquote, urlparse

try:
    from PIL import Image
except ImportError:
    Image = None

HERE = os.path.dirname(os.path.abspath(__file__))
CACHE_DIR = os.path.join(HERE, ".epub_browser_cache")
THUMB_DIR = os.path.join(CACHE_DIR, "thumbs")
ROOT = ""
CONFIG_FILE = os.path.join(CACHE_DIR, "config.json")
INDEX_V = 2  # tăng số này khi đổi cách đọc metadata để cache cũ tự quét lại
BOOKS = []  # mỗi phần tử: dict p, sz, mt, t, a, ds, cv, cm; id = vị trí trong list
LOCK = threading.Lock()
STATE = {"total": 0, "done": 0, "scanning": False, "gen": 0}


# ---------- đọc epub ----------
def local(tag):
    return tag.rsplit("}", 1)[-1]


def clean(text, keep_lines=False):
    """Bỏ thẻ HTML; keep_lines=True giữ lại các dòng/đoạn (dùng cho văn án và nội dung)."""
    text = html.unescape(text or "")
    if keep_lines:
        text = re.sub(r"(?i)<br\s*/?>|</p>|</div>|</h\d>", "\n", text)
    text = re.sub(r"<[^>]+>", " ", text)
    text = html.unescape(text)
    if keep_lines:
        text = text.replace("\r\n", "\n").replace("\r", "\n")
        lines = [re.sub(r"[ \t\u00a0]+", " ", ln).strip() for ln in text.split("\n")]
        return re.sub(r"\n{3,}", "\n\n", "\n".join(lines)).strip()
    return re.sub(r"\s+", " ", text).strip()


def open_opf(z):
    c = ET.fromstring(z.read("META-INF/container.xml"))
    opf_path = next(e.get("full-path") for e in c.iter() if local(e.tag) == "rootfile")
    return opf_path, ET.fromstring(z.read(opf_path))


def metadata_pairs(opf):
    """Mọi metadata có trong file: (khóa, giá trị)."""
    md = next((e for e in opf if local(e.tag) == "metadata"), None)
    pairs = []
    if md is None:
        return pairs
    for el in md:
        name = local(el.tag)
        if name == "meta":
            k = el.get("name") or el.get("property")
            v = el.get("content") if el.get("content") is not None else "".join(el.itertext())
        else:
            k, v = name, "".join(el.itertext())
        v = clean(v, keep_lines=(k == "description"))
        if k and v:
            pairs.append((k, v))
    return pairs


def find_cover(opf, opf_path):
    items = [e for e in opf.iter() if local(e.tag) == "item"]
    byid = {e.get("id"): e for e in items}
    cands = [e for e in items if "cover-image" in (e.get("properties") or "").split()]
    for m in opf.iter():
        if local(m.tag) == "meta" and m.get("name") == "cover" and m.get("content") in byid:
            cands.append(byid[m.get("content")])
    cands += [e for e in items if "cover" in ((e.get("id") or "") + (e.get("href") or "")).lower()]
    for e in cands:
        if (e.get("media-type") or "").startswith("image/") and e.get("href"):
            path = posixpath.normpath(posixpath.join(posixpath.dirname(opf_path), unquote(e.get("href"))))
            return path, e.get("media-type")
    return "", ""


def first_text(z, opf, opf_path, limit):
    manifest = {e.get("id"): e.get("href") for e in opf.iter() if local(e.tag) == "item"}
    base = posixpath.dirname(opf_path)
    out = ""
    for ref in (e for e in opf.iter() if local(e.tag) == "itemref"):
        href = manifest.get(ref.get("idref"))
        if not href:
            continue
        try:
            raw = z.read(posixpath.normpath(posixpath.join(base, unquote(href)))).decode("utf-8", "ignore")
        except KeyError:
            continue
        raw = re.sub(r"(?is)<(script|style)\b.*?</\1>|<head\b.*?</head>", " ", raw)
        txt = clean(raw, keep_lines=True)
        txt = re.sub(r"(?im)^\s*Nguồn:\s*[\w.-]+\.\w+\s*$", "", txt).strip()
        if re.match(r"(?i)(thông tin chung|mục lục|table of contents|contents)\b", txt):
            continue  # trang giới thiệu/mục lục, không phải nội dung truyện
        if len(txt) < 200 or len(re.findall(r"[.!?…。]", txt)) < 3:  # bìa, lời đề tặng...
            continue
        out += "\n\n" + txt
        if len(out) >= limit:
            break
    return out.strip()[:limit]


def count_chapters(z, opf, opf_path):
    """Đếm số mục 'Chương/Chapter' trong mục lục (toc.ncx hoặc nav)."""
    base = posixpath.dirname(opf_path)
    for e in opf.iter():
        if local(e.tag) != "item":
            continue
        mt, props = e.get("media-type") or "", e.get("properties") or ""
        if mt == "application/x-dtbncx+xml" or "nav" in props.split():
            try:
                raw = z.read(posixpath.normpath(posixpath.join(base, unquote(e.get("href"))))).decode("utf-8", "ignore")
            except KeyError:
                continue
            if mt == "application/x-dtbncx+xml":
                titles = re.findall(r"<text>(.*?)</text>", raw, re.S)
            else:
                titles = re.findall(r"<a\b[^>]*>(.*?)</a>", raw, re.S)
            n = sum(1 for t in titles if re.match(r"(?i)\s*(chương|chapter)\b", clean(t)))
            if n:
                return n
    return 0


def parse_book(full, rel, st):
    e = {"p": rel, "sz": st.st_size, "mt": int(st.st_mtime), "t": "", "a": "", "ds": "", "cv": "", "cm": ""}
    try:
        with zipfile.ZipFile(full) as z:
            op, opf = open_opf(z)
            for k, v in metadata_pairs(opf):
                if k == "title" and not e["t"]:
                    e["t"] = v
                elif k == "creator" and not e["a"]:
                    e["a"] = v
                elif k == "description" and not e["ds"]:
                    e["ds"] = v[:400]
            e["cv"], e["cm"] = find_cover(opf, op)
    except Exception as ex:
        e["err"] = str(ex)[:120]
    if not e["t"]:
        e["t"] = os.path.splitext(os.path.basename(rel))[0]
    return e


def index_file_for(root):
    return os.path.join(CACHE_DIR, "index_" + hashlib.sha1(root.encode()).hexdigest()[:10] + ".json")


def load_config():
    try:
        with open(CONFIG_FILE, encoding="utf-8") as f:
            return json.load(f).get("root", "")
    except Exception:
        return ""


def save_config(root):
    os.makedirs(CACHE_DIR, exist_ok=True)
    with open(CONFIG_FILE, "w", encoding="utf-8") as f:
        json.dump({"root": root}, f, ensure_ascii=False)


def start_scan(path):
    """Chọn thư mục mới: xóa danh sách cũ và quét lại (dùng cache nếu có)."""
    global ROOT
    with LOCK:
        STATE["gen"] += 1
        gen = STATE["gen"]
        ROOT = path
        BOOKS.clear()
        STATE.update(total=0, done=0, scanning=True)
    save_config(path)
    threading.Thread(target=scan, args=(gen, path), daemon=True).start()


def scan(gen, root):
    def current():
        return STATE["gen"] == gen

    index_file = index_file_for(root)
    cache = {}
    try:
        with open(index_file, encoding="utf-8") as f:
            d = json.load(f)
        if isinstance(d, dict) and d.get("v") == INDEX_V:
            cache = {e["p"]: e for e in d["books"]}
    except Exception:
        pass
    files = [os.path.join(r, f) for r, _, fs in os.walk(root) for f in fs if f.lower().endswith(".epub")]
    if not current():
        return
    STATE["total"] = len(files)

    def work(full):
        if not current():
            return
        rel = os.path.relpath(full, root).replace("\\", "/")
        try:
            st = os.stat(full)
        except OSError:
            return
        c = cache.get(rel)
        e = c if c and c["sz"] == st.st_size and c["mt"] == int(st.st_mtime) else parse_book(full, rel, st)
        with LOCK:
            if current():
                BOOKS.append(e)
                STATE["done"] += 1

    with ThreadPoolExecutor(8) as ex:
        list(ex.map(work, files))
    with LOCK:
        if not current():
            return
        STATE["scanning"] = False
        data = list(BOOKS)
    os.makedirs(CACHE_DIR, exist_ok=True)
    with open(index_file, "w", encoding="utf-8") as f:
        json.dump({"v": INDEX_V, "books": data}, f, ensure_ascii=False)
    print(f"Quét xong {len(data)} file.")


def open_path(path):
    path = os.path.abspath(os.path.expanduser(path.strip().strip('"')))
    if not os.path.isdir(path):
        return {"ok": False, "reason": "notdir"}
    start_scan(path)
    return {"ok": True, "path": path}


def pick_and_open():
    """Hiện hộp thoại chọn thư mục của hệ điều hành (tkinter, chạy ở tiến trình riêng)."""
    code = ("import tkinter as tk\nfrom tkinter import filedialog\n"
            "r = tk.Tk()\nr.withdraw()\nr.attributes('-topmost', True)\n"
            "print(filedialog.askdirectory(title='Chọn thư mục chứa sách epub'))")
    try:
        res = subprocess.run([sys.executable, "-c", code], capture_output=True, timeout=900,
                             env={**os.environ, "PYTHONIOENCODING": "utf-8"})
    except Exception:
        return {"ok": False, "reason": "notk"}
    if res.returncode != 0:
        return {"ok": False, "reason": "notk"}
    path = res.stdout.decode("utf-8", "ignore").strip()
    if not path:
        return {"ok": False, "reason": "cancel"}
    return open_path(os.path.normpath(path))


def book_detail(i):
    e = BOOKS[i]
    out = {"file": e["p"], "size": e["sz"], "pairs": [], "error": e.get("err", "")}
    try:
        with zipfile.ZipFile(os.path.join(ROOT, e["p"])) as z:
            op, opf = open_opf(z)
            out["pairs"] = metadata_pairs(opf)
            out["chapters"] = count_chapters(z, opf, op)
    except Exception as ex:
        out["error"] = str(ex)
    return out


def book_preview(i, limit=1800):
    with zipfile.ZipFile(os.path.join(ROOT, BOOKS[i]["p"])) as z:
        op, opf = open_opf(z)
        return {"text": first_text(z, opf, op, limit)}


def reveal(i):
    """Mở thư mục chứa file (và chọn sẵn file nếu hệ điều hành hỗ trợ)."""
    full = os.path.normpath(os.path.join(ROOT, BOOKS[i]["p"]))
    if sys.platform.startswith("win"):
        subprocess.Popen(f'explorer /select,"{full}"')
    elif sys.platform == "darwin":
        subprocess.Popen(["open", "-R", full])
    else:
        subprocess.Popen(["xdg-open", os.path.dirname(full)])
    return {"ok": True, "path": full}


def cover_bytes(i, thumb):
    e = BOOKS[i]
    if not e["cv"]:
        return None
    key = hashlib.sha1(f'{e["p"]}{e["mt"]}'.encode()).hexdigest()
    tp = os.path.join(THUMB_DIR, key + ".jpg")
    if thumb and Image and os.path.exists(tp):
        with open(tp, "rb") as f:
            return f.read(), "image/jpeg"
    with zipfile.ZipFile(os.path.join(ROOT, e["p"])) as z:
        data = z.read(e["cv"])
    ctype = e["cm"] or mimetypes.guess_type(e["cv"])[0] or "image/jpeg"
    if thumb and Image:
        try:
            im = Image.open(io.BytesIO(data)).convert("RGB")
            im.thumbnail((160, 240))
            buf = io.BytesIO()
            im.save(buf, "JPEG", quality=80)
            data, ctype = buf.getvalue(), "image/jpeg"
            os.makedirs(THUMB_DIR, exist_ok=True)
            with open(tp, "wb") as f:
                f.write(data)
        except Exception:
            pass
    return data, ctype


# ---------- server ----------
class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def send(self, code, body, ctype, cache=None):
        try:
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            if cache:
                self.send_header("Cache-Control", cache)
            self.end_headers()
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def js(self, obj):
        self.send(200, json.dumps(obj, ensure_ascii=False).encode(), "application/json; charset=utf-8")

    def do_GET(self):
        u = urlparse(self.path)
        q = parse_qs(u.query)
        parts = [p for p in u.path.split("/") if p]
        try:
            if not parts:
                return self.send(200, PAGE.encode(), "text/html; charset=utf-8")
            if parts == ["api", "status"]:
                with LOCK:
                    return self.js({**STATE, "loaded": len(BOOKS), "root": ROOT})
            if parts == ["api", "books"]:
                start = int(q.get("from", ["0"])[0])
                with LOCK:
                    rows = [[i, e["t"], e["a"], e["ds"], 1 if e["cv"] else 0]
                            for i, e in enumerate(BOOKS[start:], start)]
                    gen = STATE["gen"]
                return self.js({"gen": gen, "rows": rows})
            if len(parts) == 3 and parts[:2] in (["api", "book"], ["api", "preview"]):
                i = int(parts[2])
                fn = book_detail if parts[1] == "book" else book_preview
                return self.js(fn(i))
            if len(parts) == 2 and parts[0] == "cover":
                res = cover_bytes(int(parts[1]), "t" in q)
                if res is None:
                    return self.send(404, b"", "text/plain")
                return self.send(200, res[0], res[1], "public, max-age=86400")
            self.send(404, b"not found", "text/plain")
        except Exception as ex:
            self.send(500, str(ex).encode(), "text/plain; charset=utf-8")

    def do_POST(self):
        parts = [p for p in urlparse(self.path).path.split("/") if p]
        try:
            # header tùy chỉnh để trang web lạ không gọi chéo được vào máy bạn
            if not self.headers.get("X-Epub"):
                return self.send(403, b"forbidden", "text/plain")
            if len(parts) == 3 and parts[:2] == ["api", "reveal"]:
                return self.js(reveal(int(parts[2])))
            if parts == ["api", "pick"]:
                return self.js(pick_and_open())
            if parts == ["api", "open"]:
                return self.js(open_path(parse_qs(urlparse(self.path).query).get("path", [""])[0]))
            self.send(404, b"not found", "text/plain")
        except Exception as ex:
            self.send(500, str(ex).encode(), "text/plain; charset=utf-8")


PAGE = r"""<!doctype html>
<html lang="vi"><head><meta charset="utf-8"><title>EPUB Browser</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<style>
:root{--bg:#fff;--panel:#f6f6f4;--line:#e3e3df;--tx:#1d1d1b;--mut:#6b6b66;--acc:#2a5bd7;--sel:#e6edfb}
@media (prefers-color-scheme:dark){:root{--bg:#161615;--panel:#1d1d1c;--line:#2d2d2b;--tx:#ececea;--mut:#9a9a94;--acc:#7da2ff;--sel:#243152}}
*{box-sizing:border-box}
[hidden]{display:none!important}
html,body{height:100%;margin:0}
body{font:14px/1.5 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;background:var(--bg);color:var(--tx)}
#app{display:grid;grid-template-columns:380px 1fr;height:100%}
#side{display:flex;flex-direction:column;border-right:1px solid var(--line);background:var(--panel);min-height:0}
#top{padding:12px;border-bottom:1px solid var(--line)}
#q{width:100%;padding:9px 12px;border:1px solid var(--line);border-radius:8px;background:var(--bg);color:var(--tx);font:inherit}
#q:focus{outline:2px solid var(--acc);outline-offset:-1px}
#meta{display:flex;justify-content:space-between;color:var(--mut);font-size:12px;margin-top:8px}
#bar{height:3px;background:var(--line);border-radius:2px;margin-top:6px;overflow:hidden}
#bar i{display:block;height:100%;width:0;background:var(--acc);transition:width .3s}
#list{position:relative;overflow-y:auto;flex:1;min-height:0}
#spacer{width:1px}
#rows{position:absolute;top:0;left:0;right:0}
.row{position:absolute;left:0;right:0;height:72px;display:flex;gap:12px;align-items:center;padding:8px 12px;cursor:pointer;border-bottom:1px solid var(--line)}
.row:hover{background:var(--sel)}
.row.sel{background:var(--sel);box-shadow:inset 3px 0 0 var(--acc)}
.row img,.ph{width:40px;height:56px;flex:none;border-radius:3px;object-fit:cover;background:var(--line)}
.ph{display:flex;align-items:center;justify-content:center;color:var(--mut);font-weight:600}
.rt{min-width:0}
.rt .t{font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.rt .a{color:var(--mut);font-size:12.5px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#main{overflow-y:auto;min-width:0}
#empty{display:flex;align-items:center;justify-content:center;height:100%;color:var(--mut)}
#detail{max-width:860px;margin:0 auto;padding:24px 32px 48px}
#head{display:flex;gap:22px;align-items:flex-start}
#bigcover{width:150px;flex:none;border-radius:6px;box-shadow:0 2px 12px rgba(0,0,0,.2);background:var(--line);min-height:210px;object-fit:cover}
#head h1{margin:0 0 4px;font-size:22px;line-height:1.3}
#head .au{color:var(--mut);font-size:15px}
#tabs{display:flex;gap:4px;border-bottom:1px solid var(--line);margin:22px 0 18px}
#tabs button{background:none;border:0;border-bottom:2px solid transparent;padding:8px 14px;font:inherit;color:var(--mut);cursor:pointer}
#tabs button.on{color:var(--acc);border-bottom-color:var(--acc);font-weight:600}
h3{margin:22px 0 8px;font-size:13px;text-transform:uppercase;letter-spacing:.04em;color:var(--mut)}
.desc{white-space:pre-wrap;line-height:1.65}
.none{color:var(--mut);font-style:italic}
table{width:100%;border-collapse:collapse}
td{padding:7px 10px;border-bottom:1px solid var(--line);vertical-align:top;word-break:break-word}
td:first-child{width:170px;color:var(--mut)}
td small{display:block;font-size:11px;opacity:.7}
.err{color:#c0392b}
#folderbar{display:flex;align-items:center;gap:10px;margin-bottom:10px}
#folderbar button,#pathgo,.pickbtn{flex:none;padding:6px 12px;border:1px solid var(--line);border-radius:8px;background:var(--bg);color:var(--tx);font:inherit;font-size:13px;cursor:pointer}
#folderbar button:hover,#pathgo:hover,.pickbtn:hover:not(:disabled){border-color:var(--acc);color:var(--acc)}
.pickbtn:disabled{opacity:.5;cursor:wait}
#root{color:var(--mut);font-size:12.5px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;min-width:0}
#setup{max-width:460px;margin:0 auto;padding:18vh 24px 0;text-align:center}
#setup h2{margin:0 0 16px;font-size:20px}
#setup p{color:var(--mut);margin:18px 0 8px}
#setup .srow{justify-content:center}
#pathin{flex:1;min-width:0;padding:7px 12px;border:1px solid var(--line);border-radius:8px;background:var(--bg);color:var(--tx);font:inherit}
#setupmsg{margin-top:12px;color:var(--mut);min-height:1.5em}
.srow{display:flex;gap:6px}
.srow #q{flex:1;min-width:0;width:auto}
#scope{padding:0 6px;border:1px solid var(--line);border-radius:8px;background:var(--bg);color:var(--tx);font:inherit;font-size:13px}
#aw{position:relative;margin-top:8px}
#qa{width:100%;padding:7px 30px 7px 12px;border:1px solid var(--line);border-radius:8px;background:var(--bg);color:var(--tx);font:inherit}
#qa:focus{outline:2px solid var(--acc);outline-offset:-1px}
#qa-x{position:absolute;right:4px;top:2px;border:0;background:none;color:var(--mut);font-size:20px;line-height:1.5;padding:0 7px;cursor:pointer}
#qa-list{position:absolute;left:0;right:0;top:100%;margin-top:4px;max-height:300px;overflow-y:auto;background:var(--bg);border:1px solid var(--line);border-radius:8px;box-shadow:0 6px 20px rgba(0,0,0,.18);z-index:20}
.ai{padding:7px 12px;cursor:pointer;display:flex;justify-content:space-between;gap:8px}
.ai:hover{background:var(--sel)}
.ai small{color:var(--mut);flex:none}
.chk{display:flex;align-items:center;gap:6px;margin-top:8px;font-size:13px;cursor:pointer}
#actions{margin-top:14px;display:flex;align-items:center;gap:10px}
#reveal{padding:6px 12px;border:1px solid var(--line);border-radius:8px;background:var(--panel);color:var(--tx);font:inherit;font-size:13px;cursor:pointer}
#reveal:hover{border-color:var(--acc);color:var(--acc)}
.lnk{cursor:pointer;text-decoration:underline dotted}
.lnk:hover{color:var(--acc)}
.linkbtn{background:none;border:0;color:var(--acc);font:inherit;font-size:13px;cursor:pointer;padding:12px 0 6px}
#tech td{font-size:12.5px;color:var(--mut)}
@media (max-width:820px){#app{grid-template-columns:1fr;grid-template-rows:45% 55%}#side{border-right:0;border-bottom:1px solid var(--line)}#head{flex-direction:column}}
</style></head><body>
<div id="app">
  <aside id="side">
    <div id="top">
      <div id="folderbar"><button class="pickbtn" id="pick" title="Chọn thư mục sách khác">📁 Đổi thư mục</button><span id="root">Chưa chọn thư mục</span></div>
      <div class="srow">
        <input id="q" placeholder="Tìm theo tên truyện…" autofocus autocomplete="off">
        <select id="scope" title="Phạm vi tìm kiếm (Văn án: tìm trong 400 ký tự đầu của văn án)">
          <option value="t">Tên truyện</option><option value="a">Tác giả</option><option value="d">Văn án</option><option value="all">Tất cả</option>
        </select>
      </div>
      <div id="aw"><input id="qa" placeholder="Lọc theo tác giả…" autocomplete="off"><button id="qa-x" title="Bỏ lọc tác giả" hidden>×</button><div id="qa-list" hidden></div></div>
      <label class="chk"><input type="checkbox" id="nodesc"> Chỉ hiện sách thiếu văn án <span id="nodesc-n" style="color:var(--mut)"></span></label>
      <div id="meta"><span id="count">0 truyện</span><span id="prog"></span></div>
      <div id="bar"><i></i></div>
    </div>
    <div id="list"><div id="spacer"></div><div id="rows"></div></div>
  </aside>
  <main id="main">
    <div id="setup" hidden>
      <h2>Chọn thư mục chứa sách epub</h2>
      <button class="pickbtn" id="pick2">📁 Chọn thư mục…</button>
      <p>hoặc dán đường dẫn thư mục:</p>
      <div class="srow"><input id="pathin" placeholder="D:\Kho_Sach" autocomplete="off"><button id="pathgo">Mở</button></div>
      <div id="setupmsg"></div>
    </div>
    <div id="empty">Chọn một cuốn ở danh sách bên trái (có thể dùng phím ↑ ↓)</div>
    <div id="detail" hidden>
      <div id="head"><img id="bigcover" alt=""><div><h1 id="dt"></h1><div class="au" id="da"></div><div id="actions"><button id="reveal">📂 Mở thư mục chứa file</button><span id="revmsg" class="none"></span></div></div></div>
      <div id="tabs"><button data-tab="info" class="on">Thông tin</button><button data-tab="text">Đoạn đầu</button></div>
      <div id="p-info"></div>
      <div id="p-text" hidden></div>
    </div>
  </main>
</div>
<script>
const ROW=72, $=s=>document.querySelector(s);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const norm=s=>s.replace(/Đ/g,'d').replace(/đ/g,'d').normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase();
const col=new Intl.Collator('vi',{sensitivity:'base',numeric:true});
const LABELS={title:'Tên sách',creator:'Tác giả',publisher:'Nhà xuất bản',language:'Ngôn ngữ',date:'Ngày',identifier:'Mã định danh (ISBN/ID)',subject:'Chủ đề / thể loại',rights:'Bản quyền',format:'Định dạng',type:'Loại',contributor:'Đóng góp',source:'Nguồn','calibre:series':'Bộ truyện','calibre:series_index':'Tập số','calibre:title_sort':'Tên sắp xếp','calibre:timestamp':'Ngày thêm vào Calibre'};
const FIELD={all:'k',t:'kt',a:'ka',d:'kd'}, PH={all:'Tìm trong tất cả…',t:'Tìm theo tên truyện…',a:'Tìm theo tác giả…',d:'Tìm trong văn án…'};
let all=[], view=[], byId=new Map(), selId=null, raf=0, tabNow='info', previewDone=false;
let authorSel=null, authors=new Map(), noAuthorN=0, noDescN=0, curAuthors=[];
let polling=false, gen=null, root='', lastSt=null;
const j=async u=>(await fetch(u)).json();
const UUID=/^(urn:uuid:)?[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const isNoise=(k,v)=>k.startsWith('dcterms:')||k.startsWith('ibooks:')||['identifier-type','file-as','cover','generator'].includes(k)
  ||/^anonymous$/i.test(v)||/^copyright\b.*\banonymous$/i.test(v)||UUID.test(v);
const fmtSize=n=>n>1048576?(n/1048576).toFixed(1)+' MB':Math.round(n/1024)+' KB';

async function poll(){
  polling=true; let again=true;
  try{
    const st=await j('/api/status'); lastSt=st;
    if(gen!==null&&st.gen!==gen) resetAll();
    gen=st.gen;
    if(st.root!==root){root=st.root;updateRoot();}
    if(st.loaded>all.length){
      const res=await j('/api/books?from='+all.length);
      if(res.gen===gen){
        for(const r of res.rows){
          const kt=norm(r[1]),ka=norm(r[2]),kd=norm(r[3]).replace(/\s+/g,' ');
          const b={id:r[0],t:r[1],a:r[2],ds:r[3],c:r[4],kt,ka,kd,k:kt+' '+ka+' '+kd,sk:r[1].replace(/^\s*(\[[^\]]{1,20}\]\s*)+/,'')||r[1]};
          all.push(b);byId.set(b.id,b);
          if(b.a){const x=authors.get(b.a);x?x.n++:authors.set(b.a,{n:1,k:ka});}else noAuthorN++;
          if(!b.ds) noDescN++;
        }
        all.sort((x,y)=>col.compare(x.sk,y.sk));
        refilter();
      }
    }
    const pct=st.total?Math.round(st.done/st.total*100):0;
    $('#bar i').style.width=(st.scanning?pct:100)+'%';
    $('#bar').style.visibility=root&&st.scanning?'visible':'hidden';
    $('#prog').textContent=st.scanning?(st.total?`Đang quét ${st.done.toLocaleString('vi-VN')}/${st.total.toLocaleString('vi-VN')}`:'Đang tìm file .epub…'):'';
    syncMain();
    again=st.scanning||st.loaded>all.length;
  }catch(e){}
  if(again) setTimeout(poll,800); else polling=false;
}
const ensurePoll=()=>{if(!polling) poll();};

function resetAll(){
  all=[]; view=[]; byId=new Map(); selId=null; authors=new Map(); noAuthorN=0; noDescN=0; authorSel=null;
  $('#qa').value=''; $('#qa-x').hidden=true; $('#qa-list').hidden=true; $('#nodesc').checked=false;
  $('#list').scrollTop=0; refilter(); syncMain();
}
function updateRoot(){
  $('#root').textContent=root?(root.split(/[\\/]/).filter(Boolean).pop()||root):'Chưa chọn thư mục';
  $('#root').title=root; syncMain();
}
function syncMain(){
  $('#setup').hidden=!!root;
  $('#empty').hidden=!root||selId!==null;
  $('#detail').hidden=!root||selId===null;
  $('#empty').textContent=(lastSt&&root&&!lastSt.scanning&&lastSt.total===0)?'Không tìm thấy file .epub nào trong thư mục này.':'Chọn một cuốn ở danh sách bên trái (có thể dùng phím ↑ ↓)';
}
const postJ=async u=>(await fetch(u,{method:'POST',headers:{'X-Epub':'1'}})).json();
async function openPath(p){
  try{
    const r=await postJ('/api/open?path='+encodeURIComponent(p));
    if(r.ok){ $('#setupmsg').textContent=''; ensurePoll(); }
    else { $('#setupmsg').textContent='Không tìm thấy thư mục: '+p; $('#root').textContent='Không tìm thấy thư mục'; setTimeout(updateRoot,2500); }
  }catch(e){ $('#setupmsg').textContent='Không kết nối được tới app.'; }
}
async function pickFolder(){
  const btns=document.querySelectorAll('.pickbtn'); btns.forEach(b=>b.disabled=true);
  $('#setupmsg').textContent='Đang chờ bạn chọn thư mục… (hộp thoại có thể nằm sau cửa sổ trình duyệt)';
  $('#root').textContent='Đang chờ chọn thư mục…';
  let r=null;
  try{ r=await postJ('/api/pick'); }catch(e){}
  btns.forEach(b=>b.disabled=false); $('#setupmsg').textContent=''; updateRoot();
  if(r&&r.ok) ensurePoll();
  else if(!r||r.reason==='notk'){
    const p=prompt('Máy không mở được hộp thoại chọn thư mục. Dán đường dẫn thư mục sách vào đây:');
    if(p&&p.trim()) await openPath(p.trim());
  }
}

function refilter(){
  const terms=norm($('#q').value).split(/\s+/).filter(Boolean), f=FIELD[$('#scope').value], noDesc=$('#nodesc').checked;
  view=(terms.length||noDesc||authorSel!==null)?all.filter(b=>(!noDesc||!b.ds)&&(authorSel===null||b.a===authorSel)&&terms.every(t=>b[f].includes(t))):all;
  $('#nodesc-n').textContent=noDescN?'('+noDescN.toLocaleString('vi-VN')+')':'';
  $('#spacer').style.height=view.length*ROW+'px';
  const n=x=>x.toLocaleString('vi-VN');
  $('#count').textContent=n(view.length)+(view.length!==all.length?' / '+n(all.length):'')+' truyện';
  renderRows();
}

function renderRows(){
  const L=$('#list'), s=Math.max(0,Math.floor(L.scrollTop/ROW)-4), e=Math.min(view.length,s+Math.ceil(L.clientHeight/ROW)+8);
  let h='';
  for(let i=s;i<e;i++){
    const b=view[i];
    h+=`<div class="row${b.id===selId?' sel':''}" data-id="${b.id}" style="top:${i*ROW}px">`+
      (b.c?`<img loading="lazy" src="/cover/${b.id}?t=1" alt="" onerror="this.style.visibility='hidden'">`:`<div class="ph">${esc((b.t[0]||'?').toUpperCase())}</div>`)+
      `<div class="rt"><div class="t" title="${esc(b.t)}">${esc(b.t)}</div><div class="a">${esc(b.a||'—')}</div></div></div>`;
  }
  $('#rows').innerHTML=h;
}

function setTab(t){
  tabNow=t;
  document.querySelectorAll('#tabs button').forEach(b=>b.classList.toggle('on',b.dataset.tab===t));
  $('#p-info').hidden=t!=='info'; $('#p-text').hidden=t!=='text';
  if(t==='text'&&!previewDone) loadPreview();
}

async function loadPreview(){
  const id=selId; previewDone=true;
  $('#p-text').innerHTML='<p class="none">Đang đọc…</p>';
  try{
    const r=await j('/api/preview/'+id); if(id!==selId) return;
    $('#p-text').innerHTML=r.text?`<div class="desc">${esc(r.text)}…</div>`:'<p class="none">Không trích được nội dung.</p>';
  }catch(e){ if(id===selId) $('#p-text').innerHTML='<p class="none err">Không đọc được file.</p>'; }
}

async function select(id){
  const b=byId.get(id); if(!b) return;
  selId=id; previewDone=false; renderRows();
  $('#empty').hidden=true; $('#detail').hidden=false;
  $('#dt').textContent=b.t; $('#revmsg').textContent='';
  $('#da').innerHTML=b.a?`<span class="lnk" id="da-link" title="Bấm để lọc theo tác giả này">${esc(b.a)}</span>`:'';
  const img=$('#bigcover'); img.style.display=b.c?'':'none'; if(b.c) img.src='/cover/'+id;
  $('#p-info').innerHTML='<p class="none">Đang đọc…</p>';
  $('#p-text').innerHTML=''; setTab('info'); $('#main').scrollTop=0;
  try{
    const d=await j('/api/book/'+id); if(id!==selId) return;
    const desc=(d.pairs.find(p=>p[0]==='description')||[])[1];
    let h='<h3>Văn án</h3>'+(desc?`<div class="desc">${esc(desc)}</div>`:'<p class="none">File này không có văn án. Thử tab "Đoạn đầu" để xem nội dung.</p>');
    const row=(k,v)=>`<tr><td>${esc(LABELS[k]||k)}${LABELS[k]?`<small>${esc(k)}</small>`:''}</td><td>${esc(v)}</td></tr>`;
    const main=[], tech=[];
    for(const [k,v] of d.pairs){ if(k==='description') continue; (isNoise(k,v)?tech:main).push(row(k,v)); }
    if(d.chapters) main.push(`<tr><td>Số chương<small>đếm từ mục lục</small></td><td>${d.chapters}</td></tr>`);
    main.push(`<tr><td>Đường dẫn file</td><td>${esc(d.file)}</td></tr><tr><td>Dung lượng</td><td>${fmtSize(d.size)}</td></tr>`);
    h+='<h3>Metadata</h3><table>'+main.join('')+'</table>';
    if(tech.length) h+=`<button id="techbtn" class="linkbtn" data-n="${tech.length}">Hiện ${tech.length} trường kỹ thuật / trùng lặp ▾</button><table id="tech" hidden>${tech.join('')}</table>`;
    if(d.error) h+=`<p class="err">Lỗi đọc file: ${esc(d.error)}</p>`;
    $('#p-info').innerHTML=h;
  }catch(e){ if(id===selId) $('#p-info').innerHTML='<p class="err">Không đọc được file.</p>'; }
}

$('#list').addEventListener('scroll',()=>{if(!raf)raf=requestAnimationFrame(()=>{raf=0;renderRows();});});
window.addEventListener('resize',renderRows);
$('#rows').addEventListener('click',e=>{const r=e.target.closest('.row'); if(r) select(+r.dataset.id);});
$('#tabs').addEventListener('click',e=>{if(e.target.dataset.tab) setTab(e.target.dataset.tab);});
let deb; $('#q').addEventListener('input',()=>{clearTimeout(deb);deb=setTimeout(()=>{$('#list').scrollTop=0;refilter();},150);});
document.addEventListener('keydown',e=>{
  if(e.key!=='ArrowDown'&&e.key!=='ArrowUp') return;
  if(e.target.id==='qa'||e.target.tagName==='SELECT') return;
  if(!view.length) return;
  e.preventDefault();
  let i=view.findIndex(b=>b.id===selId);
  i=e.key==='ArrowDown'?Math.min(view.length-1,i+1):Math.max(0,i-1);
  const L=$('#list'), top=i*ROW;
  if(top<L.scrollTop) L.scrollTop=top; else if(top+ROW>L.scrollTop+L.clientHeight) L.scrollTop=top+ROW-L.clientHeight;
  select(view[i].id);
});
function setAuthor(a){
  authorSel=a; $('#qa').value=a===''?'(Không có tác giả)':a; $('#qa-x').hidden=false; $('#qa-list').hidden=true;
  $('#list').scrollTop=0; refilter();
}
function clearAuthor(){authorSel=null;$('#qa').value='';$('#qa-x').hidden=true;$('#list').scrollTop=0;refilter();}
function showAuthors(){
  const q=authorSel!==null?'':norm($('#qa').value.trim()), head=[], m=[];
  if(noAuthorN&&(!q||'khong co tac gia'.includes(q))) head.push(['',noAuthorN]);
  for(const [a,x] of authors) if(!q||x.k.includes(q)) m.push([a,x.n]);
  m.sort((p,r)=>r[1]-p[1]||col.compare(p[0],r[0]));
  curAuthors=head.concat(m.slice(0,40));
  const L=$('#qa-list');
  L.innerHTML=curAuthors.length?curAuthors.map((x,i)=>`<div class="ai" data-i="${i}"><span>${esc(x[0]===''?'(Không có tác giả)':x[0])}</span><small>${x[1]}</small></div>`).join(''):'<div class="ai"><span class="none">Không có tác giả khớp</span></div>';
  L.hidden=false;
}
async function reveal(){
  const id=selId, s=$('#revmsg');
  try{
    const r=await fetch('/api/reveal/'+id,{method:'POST',headers:{'X-Epub':'1'}});
    s.textContent=r.ok?'Đã mở thư mục':'Không mở được thư mục';
  }catch(e){ s.textContent='Không mở được thư mục'; }
  setTimeout(()=>{if(id===selId) s.textContent='';},2500);
}
$('#scope').addEventListener('change',()=>{$('#q').placeholder=PH[$('#scope').value];refilter();});
$('#nodesc').addEventListener('change',()=>{$('#list').scrollTop=0;refilter();});
$('#qa').addEventListener('focus',showAuthors);
$('#qa').addEventListener('input',()=>{if(authorSel!==null){authorSel=null;$('#qa-x').hidden=true;refilter();} showAuthors();});
$('#qa').addEventListener('keydown',e=>{
  if(e.key==='Escape') $('#qa-list').hidden=true;
  if(e.key==='Enter'&&!$('#qa-list').hidden&&curAuthors.length) setAuthor(curAuthors[0][0]);
});
$('#qa-list').addEventListener('click',e=>{const d=e.target.closest('.ai'); if(d&&d.dataset.i!==undefined) setAuthor(curAuthors[+d.dataset.i][0]);});
$('#qa-x').addEventListener('click',clearAuthor);
document.addEventListener('click',e=>{if(!e.target.closest('#aw')) $('#qa-list').hidden=true;});
$('#da').addEventListener('click',e=>{if(e.target.id==='da-link'){const b=byId.get(selId); if(b&&b.a) setAuthor(b.a);}});
$('#reveal').addEventListener('click',reveal);
$('#p-info').addEventListener('click',e=>{
  if(e.target.id!=='techbtn') return;
  const t=$('#tech'); t.hidden=!t.hidden;
  e.target.textContent=(t.hidden?'Hiện ':'Ẩn ')+e.target.dataset.n+' trường kỹ thuật / trùng lặp '+(t.hidden?'▾':'▴');
});
$('#pick').addEventListener('click',pickFolder);
$('#pick2').addEventListener('click',pickFolder);
$('#pathgo').addEventListener('click',()=>{const p=$('#pathin').value.trim(); if(p) openPath(p);});
$('#pathin').addEventListener('keydown',e=>{if(e.key==='Enter'){const p=e.target.value.trim(); if(p) openPath(p);}});
poll();
</script></body></html>
"""


def main():
    ap = argparse.ArgumentParser(description="Xem kho sách epub trên trình duyệt")
    ap.add_argument("folder", nargs="?", help="Thư mục chứa sách (bỏ trống để chọn ngay trong app)")
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--no-browser", action="store_true")
    a = ap.parse_args()
    if a.folder and not os.path.isdir(a.folder):
        sys.exit(f"Không tìm thấy thư mục: {a.folder}")
    start = os.path.abspath(a.folder) if a.folder else load_config()
    if start and os.path.isdir(start):
        start_scan(start)
    url = f"http://127.0.0.1:{a.port}/"
    srv = ThreadingHTTPServer(("127.0.0.1", a.port), Handler)
    print(f"Mở {url}  (Ctrl+C để tắt)")
    if not Image:
        print("Mẹo: pip install pillow để ảnh bìa trong danh sách tải nhẹ và nhanh hơn.")
    if not a.no_browser:
        webbrowser.open(url)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
