"""infinity_operad shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class InfinityOperad:
    """Best-effort shell for `infinity_operad`."""

    label: str
    infinity_category_ref: str = ""
    arities: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "InfinityOperad":
        return cls(label=label)

    def with_note(self, note: str) -> "InfinityOperad":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")

        for i, item in enumerate(self.arities):
            if not item:
                raise ValueError(f"empty arities label at index {i}")
