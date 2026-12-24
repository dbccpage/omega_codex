"""
--- yaml
title: cartographer_measure
file_name: cartographer_measure.py
file_location: ~/anomalon/anomalon_kernel/application/services/quantum/cartographer_measure.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Cartographer metrics: M_gap (magic) and VFE (variational free energy).

Re-exports from surface_code so synthesis_wizard and wizard_runner can import
from a single module without pulling the full surface code implementation.
"""

from __future__ import annotations

from anomalon_kernel.omega_py.omega_engine.python.quantum.surface_code import compute_m_gap, compute_vfe

__all__ = ["compute_m_gap", "compute_vfe"]
