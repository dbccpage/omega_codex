"""quillen_adjunction shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class QuillenAdjunction:
    """Best-effort shell for `quillen_adjunction`."""

    label: str
    left_adjoint: str = ""
    source_model_ref: str = ""
    right_adjoint: str = ""
    target_model_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "QuillenAdjunction":
        return cls(label=label)

    def with_note(self, note: str) -> "QuillenAdjunction":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
