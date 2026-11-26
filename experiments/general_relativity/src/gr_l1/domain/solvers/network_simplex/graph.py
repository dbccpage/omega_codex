"""Arc definition for integer network simplex.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional


@dataclass
class Arc:
    """An arc in the network."""

    tail: int
    head: int
    cost: int
    lower: int = 0
    upper: Optional[int] = None
    original_edge: Optional[int] = None
    orientation_sign: int = 0

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Arc):
            return False
        return (
            self.tail,
            self.head,
            self.cost,
            self.lower,
            self.upper,
            self.original_edge,
            self.orientation_sign,
        ) == (
            other.tail,
            other.head,
            other.cost,
            other.lower,
            other.upper,
            other.original_edge,
            other.orientation_sign,
        )


__all__ = ["Arc"]
