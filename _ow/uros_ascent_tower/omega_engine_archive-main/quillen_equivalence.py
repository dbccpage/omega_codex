"""quillen_equivalence shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class QuillenEquivalence:
    """Best-effort shell for `quillen_equivalence`."""

    label: str
    left_adjoint: str = ""
    source_model_ref: str = ""
    right_adjoint: str = ""
    target_model_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "QuillenEquivalence":
        return cls(label=label)

    def with_note(self, note: str) -> "QuillenEquivalence":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
