"""little_cubes_operad shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class LittleCubesOperad:
    """Best-effort shell for `little_cubes_operad`."""

    label: str
    dimension: int = 0
    arities: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "LittleCubesOperad":
        return cls(label=label)

    def with_note(self, note: str) -> "LittleCubesOperad":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")

        for i, item in enumerate(self.arities):
            if not item:
                raise ValueError(f"empty arities label at index {i}")
