"""Access to the combined last-literal report (LLR) audit harness.

The LLR harness formerly at fm/aleph_llr/ now lives at fm/aleph_ir/llr/
(combined 2026-12-13, contents byte-identical except path references).
Its Lean sources remain canonical Aleph modules
(fm/lean/Aleph/0.8.1.0.{2,3,4,5}.*LastLiteral*); this module only
locates the harness and exposes its reference oracle. AuthorityEffect: None.
"""
from pathlib import Path
import importlib.util
import sys

LLR_DIR = Path(__file__).resolve().parent.parent / "llr"

def _load(name):
    spec = importlib.util.spec_from_file_location(f"aleph_ir_llr_{name}", LLR_DIR / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod

def reference_sweep():
    """The LLR reference oracle module (canonical/decode/conflicting)."""
    return _load("reference_sweep")
