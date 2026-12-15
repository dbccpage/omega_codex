"""homotopy_category shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class HomotopyCategory:
    """Best-effort shell for `homotopy_category`."""

    label: str
    model_category_ref: str = ""
    inverted_weqs: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "HomotopyCategory":
        return cls(label=label)

    def with_note(self, note: str) -> "HomotopyCategory":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")

        for i, item in enumerate(self.inverted_weqs):
            if not item:
                raise ValueError(f"empty inverted_weqs label at index {i}")
