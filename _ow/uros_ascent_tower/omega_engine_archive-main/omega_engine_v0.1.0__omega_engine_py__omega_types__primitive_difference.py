"""Canonical PrimitiveDifference models and traits for Python (omega_types).

Formal Lean 4 backing: `OmegaCore.PrimitiveDifference`.
"""

from typing import Callable, Generic, List, TypeVar
from pydantic import BaseModel, Field

T = TypeVar("T")
C = TypeVar("C")


class PrimitiveDifferenceJudgment(BaseModel):
    left_presentation: str
    right_presentation: str
    zero_difference_relation: str
    licensed_equivalences: List[str] = Field(default_factory=list)
    quotient_residual: str
    residual_class: str
    factors_through_quotient: bool


class PrimitiveDifference(Generic[T]):
    def __init__(self, zero_fn: Callable[[T, T], bool]):
        self._zero_fn = zero_fn

    def zero_related(self, x: T, y: T) -> bool:
        return self._zero_fn(x, y)

    def invariant_on(self, witnesses: List[tuple[T, T]], phi: Callable[[T], C]) -> bool:
        for x, y in witnesses:
            if self.zero_related(x, y) and phi(x) != phi(y):
                return False
        return True

    def factors_through(
        self, witnesses: List[tuple[T, T]], phi: Callable[[T], C]
    ) -> bool:
        return self.invariant_on(witnesses, phi)
