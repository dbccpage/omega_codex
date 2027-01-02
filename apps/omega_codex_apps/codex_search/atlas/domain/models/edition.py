"""Domain value objects for Atlas editions, file inventories, and relocation verification."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class DagFileRow:
    """Single row of derivation_files.tsv."""

    path: str
    git_mode: str
    git_blob: str
    bytes_count: int
    topic: str
    kind: str
    preferred_path: str
    same_blob_paths: int
    native_artifact_owners: str
    previous_paths_json: str

    def as_tuple(self) -> tuple[Any, ...]:
        return (
            self.path,
            self.git_mode,
            self.git_blob,
            self.bytes_count,
            self.topic,
            self.kind,
            self.preferred_path,
            self.same_blob_paths,
            self.native_artifact_owners,
            self.previous_paths_json,
        )


@dataclass(frozen=True)
class EditionBuildSummary:
    revision: str
    native_node_count: int
    tfqm_node_count: int
    tfqm_route_count: int


@dataclass(frozen=True)
class RelocationVerificationReport:
    relocated_lean_files: int
    recovered_sha256_entries: int
