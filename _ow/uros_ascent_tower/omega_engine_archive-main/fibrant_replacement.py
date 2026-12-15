"""fibrant_replacement shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class FibrantReplacement:
    """Best-effort shell for `fibrant_replacement`."""

    label: str
    replacement_ref: str = ""
    fibration_ref: str = ""
    object_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "FibrantReplacement":
        return cls(label=label)

    def with_note(self, note: str) -> "FibrantReplacement":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
