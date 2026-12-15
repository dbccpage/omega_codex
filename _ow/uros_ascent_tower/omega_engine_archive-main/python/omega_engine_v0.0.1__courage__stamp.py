"""Stamp sovereign headers (SHA3-256 content hash) into all .md and .py files.

Wraps scripts/stamp_kernel_headers.py so everything runs from courage.
"""

import subprocess
import sys
from pathlib import Path

from courage.config import Paths


def run(root: Path, flags: list[str]) -> None:
    """Stamp headers — wraps stamp_kernel_headers.py."""
    paths = Paths(root)
    stamp_script = paths.stamp_script

    if not stamp_script:
        print("  Error: stamp_kernel_headers.py not found in any of:")
        candidates = [
            root / "scripts" / "stamp_kernel_headers.py",
            root.parent / "scripts" / "stamp_kernel_headers.py",
            Path.home() / "scripts" / "stamp_kernel_headers.py",
        ]
        for c in candidates:
            print(f"    {c}")
        return

    cmd = [sys.executable, str(stamp_script)] + flags
    print("=== OMEGA ENGINE STAMPER ===\n")
    result = subprocess.run(cmd, cwd=str(stamp_script.parent.parent), capture_output=False)
    return result.returncode
