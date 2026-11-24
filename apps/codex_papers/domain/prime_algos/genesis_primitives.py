"""GENESIS Foundational Primitives (19L57G1 / PrimDiff.lean).

Implements strict irreflexivity, directed 2-element initiality (D_2),
fidelity obstructions, and carrier honesty.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Generic, Tuple, TypeVar

T = TypeVar("T")


@dataclass(frozen=True)
class PrimitiveDifference(Generic[T]):
    """Witnessed difference between two distinct elements on a declared carrier.

    Enforces strict irreflexivity: irrefl_witness_ne eliminates 1-point self-loops.
    """

    source: T
    target: T
    carrier_id: str
    difference_witness: str

    def __post_init__(self) -> None:
        if self.source == self.target:
            raise ValueError(
                f"Strict Irreflexivity Violation: PrimitiveDifference requires distinct elements ({self.source} != {self.target})"
            )
        if not self.carrier_id.strip():
            raise ValueError("Carrier ID must be explicitly declared (No View From Nowhere).")


@dataclass(frozen=True)
class DirectedTwoSimplex:
    """The directed 2-element initial pointed structure D_2 mapped to Delta^1."""

    node_0: str
    node_1: str
    directed_edge: str

    def __post_init__(self) -> None:
        if self.node_0 == self.node_1:
            raise ValueError("D_2 nodes must be distinct.")


@dataclass(frozen=True)
class LossLedger:
    """Audit ledger recording dropped coordinates and forgotten distinctions."""

    dropped_coordinates: Tuple[str, ...] = field(default_factory=tuple)
    dropped_phases: Tuple[str, ...] = field(default_factory=tuple)
    rationale: str = ""

    def is_empty(self) -> bool:
        return len(self.dropped_coordinates) == 0 and len(self.dropped_phases) == 0


@dataclass(frozen=True)
class FidelityObstruction:
    """Fidelity obstruction relative to a declared protected property P."""

    protected_property: str
    carrier_id: str
    loss_ledger: LossLedger
    is_obstructed: bool

    def has_debt(self) -> bool:
        return not self.loss_ledger.is_empty()
