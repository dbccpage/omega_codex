"""algebra_over_operad shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class AlgebraOverOperad:
    """Best-effort shell for `algebra_over_operad`."""

    label: str
    operad_ref: str = ""
    carrier_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "AlgebraOverOperad":
        return cls(label=label)

    def with_note(self, note: str) -> "AlgebraOverOperad":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
