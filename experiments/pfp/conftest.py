"""Make the ops packages importable from the rest of this tree.

EIS and the operad tests import ``operating_system``, ``operations``, and
``governance`` as top-level packages. Those packages live in ``ops/``.
"""
from __future__ import annotations

import sys
from pathlib import Path

_OPS = Path(__file__).resolve().parent / "ops"
if _OPS.is_dir():
    ops_path = str(_OPS)
    if ops_path not in sys.path:
        sys.path.insert(0, ops_path)
