"""monoidal_model_category shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class MonoidalModelCategory:
    """Best-effort shell for `monoidal_model_category`."""

    label: str
    model_category_ref: str = ""
    monoidal_structure_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "MonoidalModelCategory":
        return cls(label=label)

    def with_note(self, note: str) -> "MonoidalModelCategory":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
