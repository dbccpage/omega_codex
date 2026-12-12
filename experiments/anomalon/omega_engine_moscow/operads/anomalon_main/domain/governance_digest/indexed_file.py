"""IndexedFile record for governance digest and apply.

AuthorityEffect: None. Source observation or snapshot record.
"""

from __future__ import annotations

from dataclasses import dataclass

from .constants import validate_sha256


@dataclass(frozen=True)
class IndexedFile:
    corpus: str
    relative_path: str
    sha256: str

    def __post_init__(self) -> None:
        if not isinstance(self.corpus, str) or not self.corpus:
            raise ValueError(f"corpus must be a non-empty string, got {self.corpus!r}")
        if not isinstance(self.relative_path, str) or not self.relative_path:
            raise ValueError(f"relative_path must be a non-empty string, got {self.relative_path!r}")
        validate_sha256(self.sha256, "sha256")
