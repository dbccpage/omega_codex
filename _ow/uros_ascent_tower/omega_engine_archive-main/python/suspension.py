"""suspension shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class Suspension:
    """Best-effort shell for `suspension`."""

    label: str
    source_ref: str = ""
    target_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "Suspension":
        return cls(label=label)

    def with_note(self, note: str) -> "Suspension":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
