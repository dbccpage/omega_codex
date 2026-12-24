"""operad shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
Arities as Vec of operation labels.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class Operad:
    """Best-effort shell for a (symmetric) operad."""

    label: str
    arities: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "Operad":
        return cls(label=label)

    def with_note(self, note: str) -> "Operad":
        self.notes.append(note)
        return self

    def with_operation(self, operation_label: str) -> "Operad":
        self.arities.append(operation_label)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
        for i, op in enumerate(self.arities):
            if not op:
                raise ValueError(f"empty operation label at arity index {i}")
