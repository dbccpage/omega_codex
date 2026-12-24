#!/usr/bin/env python3
"""Build PDF only after the canonical math spine and every source occurrence agree."""

from __future__ import annotations

import shutil
import sys
from pathlib import Path

from paper_spine import build


def main() -> int:
    missing = [tool for tool in ("pandoc", "xelatex", "pdftotext") if shutil.which(tool) is None]
    if missing:
        print(
            f"BLOCKED: PDF rendering requires external tool(s) not found on PATH: {', '.join(missing)}",
            file=sys.stderr,
        )
        return 1
    build(Path(__file__).resolve().parents[1])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
