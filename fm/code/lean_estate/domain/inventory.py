"""The Lean file inventory: one record per Lean source file, grouped into shards.

A record says what the bytes are (size, SHA-256), what the header imports name
(source-level parse, not elaboration), which collection owns the file, and the
provenance facts that are recorded for that one file. Collection-level facts live
in the index, not in every record.
"""
from __future__ import annotations

from dataclasses import dataclass, field

from .values import UNKNOWN

SPLIT_DIRS = ("Math", "Math/Gln", "External")
ROOT_SHARD = "_root"
SCHEMA_TREE = "lean_tree_index_v1"
SCHEMA_SHARD = "lean_tree_shard_v1"
SCHEMA_SUMMARY = "lean_summary_v1"
SCHEMA_PROCESSING = "lean_processing_register_v1"

RECORD_FIELDS = (
    "path",
    "module",
    "module_root",
    "bytes",
    "sha256",
    "collection",
    "imports",
    "import_parse_anomalies",
    "import_refusal",
    "history",
    "license_credits",
    "aleph",
)


def shard_key(relpath: str, split_dirs: tuple[str, ...] = SPLIT_DIRS) -> str:
    """Shard of a path relative to the inventory root.

    Files directly in the root go to ``_root``. A top directory is one shard unless it is
    a split directory, in which case its children are shards (and its own files go to
    ``<dir>/_root``). Split directories nest (``Math`` then ``Math/Gln``).
    """
    parts = relpath.split("/")
    if len(parts) == 1:
        return ROOT_SHARD
    depth = 1
    while depth < len(parts) and "/".join(parts[:depth]) in split_dirs:
        depth += 1
    if depth >= len(parts):
        return "/".join(parts[:-1]) + "/" + ROOT_SHARD
    return "/".join(parts[:depth])


@dataclass
class LeanFileRecord:
    path: str
    module: str
    module_root: str
    bytes: int
    sha256: str
    collection: str
    imports: list[str] | str = field(default_factory=list)
    import_parse_anomalies: int | str = 0
    import_refusal: dict | None = None
    history: dict | None = None
    license_credits: list[str] = field(default_factory=list)
    aleph: dict | None = None

    def to_json(self) -> dict:
        return {name: getattr(self, name) for name in RECORD_FIELDS}

    @classmethod
    def from_json(cls, data: dict) -> LeanFileRecord:
        return cls(**{name: data.get(name) for name in RECORD_FIELDS if name in data})

    @property
    def parsed(self) -> bool:
        return self.imports != UNKNOWN


@dataclass
class ChangeSet:
    """Differences between the previous inventory and this one."""

    previous_files: int | None = None
    added: int = 0
    modified: int = 0
    renamed: int = 0
    deleted: int = 0
    unchanged: int = 0
    renames: list[dict] = field(default_factory=list)
    sample_added: list[str] = field(default_factory=list)
    sample_modified: list[str] = field(default_factory=list)
    sample_deleted: list[str] = field(default_factory=list)

    def to_json(self) -> dict:
        return {
            "previous_inventory_files": self.previous_files,
            "added": self.added,
            "modified": self.modified,
            "renamed": self.renamed,
            "deleted": self.deleted,
            "unchanged": self.unchanged,
            "renames_sample": self.renames,
            "added_sample": self.sample_added,
            "modified_sample": self.sample_modified,
            "deleted_sample": self.sample_deleted,
        }
