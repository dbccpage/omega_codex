"""dg_category shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
Objects + Hom complexes as degree labels.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List, Optional


@dataclass
class HomComplex:
    """Hom-complex shell: degree labels for a single Hom space."""

    source: str
    target: str
    degree_labels: List[str] = field(default_factory=list)

    def validate_shell(self) -> None:
        if not self.source:
            raise ValueError("empty HomComplex source")
        if not self.target:
            raise ValueError("empty HomComplex target")
        for i, d in enumerate(self.degree_labels):
            if not d:
                raise ValueError(f"empty degree label at index {i}")


@dataclass
class DgCategory:
    """Best-effort shell for a dg-category."""

    label: str
    objects: List[str] = field(default_factory=list)
    hom_complexes: List[HomComplex] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "DgCategory":
        return cls(label=label)

    def with_note(self, note: str) -> "DgCategory":
        self.notes.append(note)
        return self

    def with_object(self, object_label: str) -> "DgCategory":
        self.objects.append(object_label)
        return self

    def with_hom(
        self, source: str, target: str, degree_labels: Optional[List[str]] = None
    ) -> "DgCategory":
        self.hom_complexes.append(
            HomComplex(
                source=source,
                target=target,
                degree_labels=list(degree_labels or []),
            )
        )
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
        for i, o in enumerate(self.objects):
            if not o:
                raise ValueError(f"empty object label at index {i}")
        for i, h in enumerate(self.hom_complexes):
            try:
                h.validate_shell()
            except ValueError as e:
                raise ValueError(f"hom_complexes[{i}]: {e}") from e
