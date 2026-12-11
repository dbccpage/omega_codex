from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence
from .colours_support import ADMITTED_FINITE_COLOURS
from .invalid_colour_error import InvalidColourError
from omega_engine_operations.domain.rop.result import Err, Ok, Result


@dataclass(frozen=True)
class Colour:
    """Strongly-typed colour object for the operad."""

    name: str

    @classmethod
    def create(cls, name: object) -> Result[Colour, InvalidColourError]:
        """Validate an external colour before constructing the immutable value."""
        if type(name) is not str or name not in ADMITTED_FINITE_COLOURS:
            return Err(InvalidColourError(f"Colour {name!r} is not admitted"))
        return Ok(cls(name))

    def __post_init__(self) -> None:
        if not isinstance(self.name, str) or not self.name.strip():
            raise ValueError("Colour name must be a non-empty string.")
        if self.name not in ADMITTED_FINITE_COLOURS:
            raise ValueError(
                f"Colour '{self.name}' not in admitted finite colours: {ADMITTED_FINITE_COLOURS}"
            )

    def __str__(self) -> str:
        return self.name

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.name == other.name

    def __hash__(self) -> int:
        return hash((type(self), self.name))
