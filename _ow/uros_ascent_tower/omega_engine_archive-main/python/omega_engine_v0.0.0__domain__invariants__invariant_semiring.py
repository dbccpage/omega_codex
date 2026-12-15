"""
--- yaml
title: invariant_semiring
file_name: invariant_semiring.py
file_location: anomalon_kernel/domain/value_objects/
status: Mature
invariance_level: Tier 7
logic_system: Invariant semiring (max/min) for gate scores
substrate: Python
---

Score: ⊕ (max) and ⊗ (min) for gate score composition.
Moved from infrastructure to domain per Clean Architecture (domain owns value objects).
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
    """Score in [0.0, 1.0]; ⊕ = max, ⊗ = min. Immutable."""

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
