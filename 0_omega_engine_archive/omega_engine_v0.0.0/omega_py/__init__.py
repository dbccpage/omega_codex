"""
--- yaml
title: omega_engine_init
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/omega_py/omega_engine/__init__.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  omega_engine shim package. Re-exports actual engine modules from
  application/services/ so that legacy import paths like
  omega_py.omega_engine.python.retinue.model_router resolve to the real
  implementations. This entire package is a thin adapter — when the Rust
  port is complete, these re-exports will point to PyO3 bindings in
  anomalon_core instead.
---
"""

from anomalon_kernel.omega_py.omega_engine._core import (
    InvariantSeverity,
    OmegaEngine,
    OmegaVerdict,
    SovereignResult,
    compute_prompt_geometry,
)

__all__ = [
    "OmegaEngine",
    "OmegaVerdict",
    "SovereignResult",
    "compute_prompt_geometry",
    "InvariantSeverity",
]
