"""spectrum shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
Spectrum levels as Vec labels.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class Spectrum:
    """Best-effort shell for a spectrum."""

    label: str
    levels: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "Spectrum":
        return cls(label=label)

    def with_note(self, note: str) -> "Spectrum":
        self.notes.append(note)
        return self

    def with_level(self, level_label: str) -> "Spectrum":
        self.levels.append(level_label)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
        for i, level in enumerate(self.levels):
            if not level:
                raise ValueError(f"empty spectrum level label at index {i}")
