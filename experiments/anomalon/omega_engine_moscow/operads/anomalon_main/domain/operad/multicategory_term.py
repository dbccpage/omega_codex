"""Planar residual-coloured term value object."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class MulticategoryTerm:
    """A planar term whose slots are colours or nested terms."""

    op: Any
    inputs: tuple[str, ...]
    output: str
    slots: tuple[str | MulticategoryTerm, ...] | None = None

    def __post_init__(self) -> None:
        slots = tuple(self.inputs) if self.slots is None else tuple(self.slots)
        flattened = tuple(
            colour
            for slot in slots
            for colour in (slot.inputs if isinstance(slot, MulticategoryTerm) else (slot,))
        )
        if flattened != self.inputs or any(
            not isinstance(slot, (str, MulticategoryTerm)) for slot in slots
        ):
            raise ValueError("Term inputs must match its ordered free slots")
        object.__setattr__(self, "slots", slots)

    @property
    def children(self) -> tuple[MulticategoryTerm, ...]:
        assert self.slots is not None
        return tuple(slot for slot in self.slots if isinstance(slot, MulticategoryTerm))

    def is_atomic(self) -> bool:
        return not self.children
