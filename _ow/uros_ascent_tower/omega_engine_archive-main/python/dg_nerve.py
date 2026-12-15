"""dg_nerve shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class DgNerve:
    """Best-effort shell for `dg_nerve`."""

    label: str
    dg_category_ref: str = ""
    levels: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "DgNerve":
        return cls(label=label)

    def with_note(self, note: str) -> "DgNerve":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")

        for i, item in enumerate(self.levels):
            if not item:
                raise ValueError(f"empty levels label at index {i}")
