"""computation-suite-loader

The monograph gate lives in experiments/computation/code.
This path stays so the package code directory still resolves.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path
import sys

_CANONICAL = Path(__file__).resolve().parents[2].joinpath("code", "check_computation_monograph.py")


def _load():
    spec = importlib.util.spec_from_file_location("check_computation_monograph", _CANONICAL)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {_CANONICAL}")
    module = importlib.util.module_from_spec(spec)
    sys.modules["check_computation_monograph"] = module
    spec.loader.exec_module(module)
    return module


_IMPL = _load()
main = _IMPL.main

if __name__ == "__main__":
    raise SystemExit(main())
