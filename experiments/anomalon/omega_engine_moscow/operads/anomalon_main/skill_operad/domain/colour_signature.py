from __future__ import annotations

from dataclasses import dataclass
from typing import FrozenSet, Iterable, Sequence
from .errors import InvalidColourError
from .colours_support import ADMITTED_FINITE_COLOURS
from .colour import Colour


@dataclass(frozen=True)
class ColourSignature:
    """The source colour sequence and target colour for an operation."""

    source: tuple[Colour, ...]
    target: Colour

    @property
    def arity(self) -> int:
        return len(self.source)

    @classmethod
    def from_strings(cls, source: Sequence[str], target: str) -> ColourSignature:
        from .colour import Colour

        return cls(source=tuple((Colour(s) for s in source)), target=Colour(target))

    def to_tuple(self) -> tuple[tuple[str, ...], str]:
        return (tuple((c.name for c in self.source)), self.target.name)

    def validate_admitted(self, vocabulary: FrozenSet[str] = ADMITTED_FINITE_COLOURS) -> None:
        for c in self.source:
            if not c.is_admitted(vocabulary):
                raise InvalidColourError(f"Unadmitted source colour: {c.name}")
        if not self.target.is_admitted(vocabulary):
            raise InvalidColourError(f"Unadmitted target colour: {self.target.name}")
