"""nonsymmetric_operad shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class NonsymmetricOperad:
    """Best-effort shell for `nonsymmetric_operad`."""

    label: str
    arities: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "NonsymmetricOperad":
        return cls(label=label)

    def with_note(self, note: str) -> "NonsymmetricOperad":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")

        for i, item in enumerate(self.arities):
            if not item:
                raise ValueError(f"empty arities label at index {i}")
