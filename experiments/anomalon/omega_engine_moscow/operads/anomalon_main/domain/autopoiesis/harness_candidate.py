"""HarnessCandidateV1 domain model.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from typing import Any

from .campaign_profile import ALLOWED_FILES, require_digest
from .learning_common import digest


@dataclass(frozen=True)
class HarnessCandidateV1:
    source: str
    parent: str
    files: tuple[tuple[str, str], ...]
    strategy: str
    mutation: str
    schema: str = "oeop.harness-candidate.v1"

    def __post_init__(self) -> None:
        require_digest(self.source)
        require_digest(self.parent)
        if self.schema != "oeop.harness-candidate.v1" or any(
            type(v) is not str or not v.strip() or len(v) > 1024
            for v in (self.strategy, self.mutation)
        ):
            raise ValueError("INVALID_CANDIDATE")
        if type(self.files) is not tuple or set(k for k, _ in self.files) != ALLOWED_FILES:
            raise ValueError("CANDIDATE_EDIT_SURFACE")
        if len(self.files) != len(ALLOWED_FILES):
            raise ValueError("DUPLICATE_PATH")
        if any(
            type(v) is not str or not v.strip() or len(v.encode()) > 16384 for _, v in self.files
        ):
            raise ValueError("CANDIDATE_FILE_BOUND")
        if len(json.dumps(dict(self.files), sort_keys=True)) > 3600:
            raise ValueError("CANDIDATE_REENTRY_CONTEXT_BOUND")

    @property
    def candidate_id(self) -> str:
        return digest(self.to_dict())

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "source": self.source,
            "parent": self.parent,
            "files": dict(self.files),
            "strategy": self.strategy,
            "mutation": self.mutation,
        }

    @classmethod
    def from_dict(cls, value: Any) -> HarnessCandidateV1:
        if (
            type(value) is not dict
            or set(value) != {"schema", "source", "parent", "files", "strategy", "mutation"}
            or type(value["files"]) is not dict
        ):
            raise ValueError("CANDIDATE_FIELDS")
        return cls(**{**value, "files": tuple(sorted(value["files"].items()))})


__all__ = ["HarnessCandidateV1"]
