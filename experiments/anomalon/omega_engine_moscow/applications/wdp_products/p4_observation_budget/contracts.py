"""P4 observation-budget planner: typed skeleton.

Chooses a cheapest sufficient instrument suite for a declared completion target
(WDP 14.6, GEN-WDP-46/47, Appendix T WDP-DIM-1). AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Literal, Protocol

from pydantic import Field, field_validator, model_validator

from omega_engine_applications.wdp_products.base import FrozenModel
from omega_engine_applications.wdp_products.kernel.contracts import TypedRefusal, is_rational_text


class Instrument(FrozenModel):
    instrument_id: str = Field(min_length=1)
    price: str

    @field_validator("price")
    @classmethod
    def _price(cls, value: str) -> str:
        if not is_rational_text(value) or Fraction(value) < 0:
            raise ValueError("price must be a nonnegative exact rational string")
        return value


class CompletionTarget(FrozenModel):
    """What the suite must separate: raw states, a declared quotient, or both."""

    kind: Literal["raw", "quotient", "both"]
    pairs_to_separate: tuple[tuple[str, str], ...] = Field(min_length=1)


class SuiteVerdict(FrozenModel):
    """Either a sufficient suite with its exact cost, or a typed infeasibility."""

    feasible: bool
    suite: tuple[str, ...] = ()
    cost: str | None = None
    unresolved_pairs: tuple[tuple[str, str], ...] = ()
    authority_effect: Literal["None"] = "None"

    @model_validator(mode="after")
    def _shape(self) -> SuiteVerdict:
        if self.feasible:
            if not self.suite:
                raise ValueError("a feasible verdict names at least one instrument")
            if self.cost is None or not is_rational_text(self.cost) or Fraction(self.cost) < 0:
                raise ValueError("a feasible verdict has an exact nonnegative cost")
            if self.unresolved_pairs:
                raise ValueError("a feasible verdict leaves no pair unresolved")
        elif self.cost is not None or self.suite or not self.unresolved_pairs:
            raise ValueError("an infeasible verdict names the pairs no instrument separates")
        return self


class ObservationPlanner(Protocol):
    def plan(
        self, instruments: tuple[Instrument, ...], target: CompletionTarget
    ) -> SuiteVerdict | TypedRefusal: ...

    def verify(
        self, instruments: tuple[Instrument, ...], target: CompletionTarget, verdict: SuiteVerdict
    ) -> bool: ...


for _model in (Instrument, CompletionTarget, SuiteVerdict):
    _model.model_rebuild()
