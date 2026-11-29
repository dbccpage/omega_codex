"""computation-suite-loader

The replay implementation lives in experiments/computation/code.
This path stays so monograph links and the package code directory still resolve.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path
import sys

_CANONICAL = Path(__file__).resolve().parents[2].joinpath("code", "signed_tensor_reframing_replay.py")


def _load():
    spec = importlib.util.spec_from_file_location("signed_tensor_reframing_replay", _CANONICAL)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {_CANONICAL}")
    module = importlib.util.module_from_spec(spec)
    sys.modules["signed_tensor_reframing_replay"] = module
    spec.loader.exec_module(module)
    return module


_IMPL = _load()
main = _IMPL.main

if __name__ == "__main__":
    raise SystemExit(main())
