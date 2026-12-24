"""Best-effort shell mirror of Rust `simplicial/internal_hom_simplicial.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class InternalHomSimplicial:
    """Shell record for `internal_hom_simplicial`."""

    name: str
    domain_ref: str
    codomain_ref: str
    mapping_space_ref: str = ""
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> InternalHomSimplicial:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("internal_hom_simplicial name must be non-empty")
        if not self.domain_ref or not self.codomain_ref:
            raise ValueError("domain/codomain refs required")
