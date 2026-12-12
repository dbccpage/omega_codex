from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence
from .colours import Colour, ColourSignature
from .errors import ArityMismatchError


@dataclass(frozen=True)
class OperationId:
    """Unique identifier for an operad operation or skill."""

    value: str

    def __post_init__(self) -> None:
        if not isinstance(self.value, str) or not self.value.strip():
            raise ValueError("OperationId value must be a non-empty string.")

    @property
    def is_unit(self) -> bool:
        return self.value.startswith("id_")

    @classmethod
    def unit_for(cls, colour: Colour | str) -> OperationId:
        c_name = colour.name if isinstance(colour, Colour) else str(colour)
        return cls(f"id_{c_name}")

    def __str__(self) -> str:
        return self.value

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.value == other.value

    def __hash__(self) -> int:
        return hash((type(self), self.value))
