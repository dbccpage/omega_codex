"""stable_infinity_category shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class StableInfinityCategory:
    """Best-effort shell for `stable_infinity_category`."""

    label: str
    zero_object: str = ""
    loop_ref: str = ""
    suspension_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "StableInfinityCategory":
        return cls(label=label)

    def with_note(self, note: str) -> "StableInfinityCategory":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
