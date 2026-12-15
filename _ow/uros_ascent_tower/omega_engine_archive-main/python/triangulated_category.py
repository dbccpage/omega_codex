"""triangulated_category shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class TriangulatedCategory:
    """Best-effort shell for `triangulated_category`."""

    label: str
    shift_ref: str = ""
    distinguished_triangles: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "TriangulatedCategory":
        return cls(label=label)

    def with_note(self, note: str) -> "TriangulatedCategory":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")

        for i, item in enumerate(self.distinguished_triangles):
            if not item:
                raise ValueError(f"empty distinguished_triangles label at index {i}")
