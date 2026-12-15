"""
--- yaml
title: exceptions
file_name: exceptions.py
file_location: ~/anomalon/anomalon_kernel/gates/
status: Mature
invariance_level: Tier 1
logic_system: Profunctor / Topos
substrate: Python
---
"""

from __future__ import annotations

from anomalon_kernel.domain.primitives.morphism import SymmetryViolation  # noqa: F401 -- re-export base


class GateSymmetryViolation(SymmetryViolation):
    """Raised when a sprint gate check fails.

    Extends the base SymmetryViolation with gate-specific context.

    Attributes:
        gate_name: Name of the gate that failed.
        reason: Human-readable explanation.
    """

    def __init__(self, gate_name: str, reason: str) -> None:
        self.gate_name = gate_name
        self.reason = reason
        super().__init__(f"Gate '{gate_name}' failed: {reason}")


class VerificationError(Exception):
    """Raised when an artifact has no proofs or invalid proofs (e.g. commit refused).

    Sprint 139 – STORY-139-004. [WT-001]
    """

    def __init__(self, reason: str) -> None:
        self.reason = reason
        super().__init__(reason)
