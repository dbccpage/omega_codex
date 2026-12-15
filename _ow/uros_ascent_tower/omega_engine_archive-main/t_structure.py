"""t_structure shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class TStructure:
    """Best-effort shell for `t_structure`."""

    label: str
    aisle_ref: str = ""
    coaisle_ref: str = ""
    category_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "TStructure":
        return cls(label=label)

    def with_note(self, note: str) -> "TStructure":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
