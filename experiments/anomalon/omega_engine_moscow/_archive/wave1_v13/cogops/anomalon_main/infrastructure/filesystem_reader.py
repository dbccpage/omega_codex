"""Read one admitted subject from a checkout root. AuthorityEffect: None."""

from __future__ import annotations

from pathlib import Path

from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result


class FilesystemSubjectReader:
    def __init__(self, root: Path) -> None:
        self.root = root.resolve()

    def read(self, path: str) -> Result[bytes, Refusal]:
        candidate = (self.root / path).resolve()
        if not candidate.is_relative_to(self.root):
            return Err(Refusal(RefusalCode.OUTSIDE_CONTAINMENT, "resolved path left the root"))
        if not candidate.is_file():
            return Err(Refusal(RefusalCode.SUBJECT_MISSING, path))
        try:
            return Ok(candidate.read_bytes())
        except OSError as exc:
            return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, str(exc)))
