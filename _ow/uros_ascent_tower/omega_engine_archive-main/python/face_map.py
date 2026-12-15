"""Best-effort shell mirror of Rust `simplicial/face_map.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class FaceMap:
    """Shell record for `face_map`."""

    name: str
    dimension: int
    face_index: int
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> FaceMap:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("face_map name must be non-empty")
        if self.dimension == 0:
            raise ValueError("face map requires dimension >= 1")
        if self.face_index > self.dimension:
            raise ValueError("face index out of range")
