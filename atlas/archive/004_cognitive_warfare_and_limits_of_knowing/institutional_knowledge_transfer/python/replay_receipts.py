"""Record one replay against the audit edition and validate the resulting evidence bundle."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from editions import BASE, OUT, RECORDED_TRANSFER, ROOT, git


def execution_context(inputs):
    files = [*inputs, Path(__file__), Path(__file__).with_name("editions.py")]
    return {"source_revision": BASE, "execution_revision": git("rev-parse", "HEAD").decode().strip(),
            "execution_inputs": {f.relative_to(ROOT).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest()
                                 for f in files}}


def json_bytes(value, original):
    text = json.dumps(value, ensure_ascii=False, indent=2) + "\n"
    if b"\r\n" in original:
        text = text.replace("\n", "\r\n")
    return text.encode("utf-8")


def replace_bytes(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        temp = Path(f.name)
        try:
            f.write(data)
        except BaseException:
            f.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        temp.replace(path)
    finally:
        temp.unlink(missing_ok=True)


def record_replay(records):
    # An OS file lock is released even if the recorder exits unexpectedly.
    key = hashlib.sha256(str(ROOT).encode()).hexdigest()
    lock = Path(tempfile.gettempdir()) / ("omega-transfer-" + key + ".lock")
    with lock.open("a+b") as guard:
        if os.name == "nt":
            import msvcrt
            guard.seek(0)
            msvcrt.locking(guard.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        manifest = OUT / "source_manifest.json"
        original = {OUT / "receipts" / name: (OUT / "receipts" / name).read_bytes() for name in records}
        updated = {p: json_bytes(records[p.name], old) for p, old in original.items()}
        original[manifest] = manifest.read_bytes()
        index = json.loads(original[manifest])
        by_path = {row["path"]: row for row in index["file_hashes"]}
        for p, data in updated.items():
            by_path[(RECORDED_TRANSFER / p.relative_to(OUT)).as_posix()].update(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
        updated[manifest] = json_bytes(index, original[manifest])
        report = OUT / "validation_report.json"
        original[report] = report.read_bytes()
        try:
            for p, data in updated.items():
                replace_bytes(p, data)
            subprocess.run([sys.executable, "-B", str(OUT / "python/validate.py"), "--record"], check=True)
        except BaseException:
            for p, data in original.items():
                replace_bytes(p, data)
            raise
