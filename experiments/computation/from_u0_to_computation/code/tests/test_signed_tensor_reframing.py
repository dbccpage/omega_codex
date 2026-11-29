"""computation-suite-loader

The signed-tensor tests live in experiments/computation/code/tests.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path
import sys

_CANONICAL = Path(__file__).resolve().parents[3].joinpath(
    "code", "tests", "test_signed_tensor_reframing.py"
)


def _load():
    spec = importlib.util.spec_from_file_location("test_signed_tensor_reframing", _CANONICAL)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {_CANONICAL}")
    module = importlib.util.module_from_spec(spec)
    sys.modules["test_signed_tensor_reframing"] = module
    spec.loader.exec_module(module)
    return module


if __name__ == "__main__":
    module = _load()
    raise SystemExit(module.unittest.main(module=module))
