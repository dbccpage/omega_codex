"""bimodule_over_operad shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class BimoduleOverOperad:
    """Best-effort shell for `bimodule_over_operad`."""

    label: str
    right_operad_ref: str = ""
    carrier_ref: str = ""
    left_operad_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "BimoduleOverOperad":
        return cls(label=label)

    def with_note(self, note: str) -> "BimoduleOverOperad":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
