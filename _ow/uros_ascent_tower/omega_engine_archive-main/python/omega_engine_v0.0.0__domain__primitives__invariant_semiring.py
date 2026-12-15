"""
--- yaml
title: invariant_semiring
file_name: invariant_semiring.py
file_location: ~/anomalon/anomalon_kernel/domain/primitives/invariant_semiring.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Score: max/min semiring for gate scores. Domain value object (Clean Architecture).
"""

from __future__ import annotations

import math
from dataclasses import dataclass


def _clamp(value: float) -> float:
    if math.isnan(value):
        return 0.0
    if math.isinf(value):
        return 1.0 if value > 0 else 0.0
    return max(0.0, min(1.0, value))


@dataclass(frozen=True)
class Score:
    """Score in [0.0, 1.0]; max and min. Immutable."""

    value: float

    def __post_init__(self) -> None:
        object.__setattr__(self, "value", _clamp(self.value))

    @staticmethod
    def zero() -> Score:
        return Score(0.0)

    @staticmethod
    def one() -> Score:
        return Score(1.0)

    def __add__(self, other: Score) -> Score:
        return Score(max(self.value, other.value))

    def __mul__(self, other: Score) -> Score:
        return Score(min(self.value, other.value))


__all__ = ["Score"]
