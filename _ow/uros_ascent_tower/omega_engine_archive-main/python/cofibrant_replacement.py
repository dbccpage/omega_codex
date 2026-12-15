"""cofibrant_replacement shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class CofibrantReplacement:
    """Best-effort shell for `cofibrant_replacement`."""

    label: str
    cofibration_ref: str = ""
    replacement_ref: str = ""
    object_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "CofibrantReplacement":
        return cls(label=label)

    def with_note(self, note: str) -> "CofibrantReplacement":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
