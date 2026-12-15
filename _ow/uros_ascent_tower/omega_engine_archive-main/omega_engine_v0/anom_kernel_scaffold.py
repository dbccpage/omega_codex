"""
--- yaml
title: anom_kernel_scaffold
file_name: anom_kernel_scaffold.py
file_location: ~/anomalon/backend/engines/
status: Crystallized
invariance_level: Tier 0
logic_system: Meta-10 Sovereign Logic
substrate: Python (Impossible)
---
"""

from anomalon_kernel.infrastructure.morphism import (
    IAnomalon,
    LinearMeta,
    Morph,
    SymmetryViolation,
    Term,
    lambda_kernel,
    resonant,
)

# Engine-level specialization (Meta-9 Governance)
# This file serves as the entry point for engine-specific sovereign logic.

__all__ = [
    "IAnomalon", "Morph", "Term", "LinearMeta",
    "SymmetryViolation", "resonant", "lambda_kernel"
]
