import os
import shutil
import socket
import subprocess
import sys
import time
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parents[2]


def has_playwright():
    if os.environ.get("CI"):
        return True  # in CI a missing browser is a failure, not a skipped test
    return shutil.which("node") and subprocess.run(
        ["node", "-e", "require('playwright')"], capture_output=True).returncode == 0


@pytest.mark.skipif(not has_playwright(), reason="node playwright is not installed; the UI is NOT checked")
def test_ui_drives_the_real_backend():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    server = subprocess.Popen(
        [sys.executable, "-m", "uvicorn", "frontend.api.app:app", "--port", str(port)],
        cwd=CODE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        for _ in range(100):
            try:
                socket.create_connection(("127.0.0.1", port), 0.1).close()
                break
            except OSError:
                time.sleep(0.1)
        done = subprocess.run(["node", "tests/e2e/ui.cjs", f"http://127.0.0.1:{port}"],
                              cwd=CODE, capture_output=True, text=True, timeout=90)
        assert done.returncode == 0, done.stderr + done.stdout
    finally:
        server.terminate()
        server.wait(10)
