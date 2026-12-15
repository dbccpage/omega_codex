"""HarvestRecord and Merkle calculation domain models.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import struct
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Any, Mapping, Sequence


def freeze_metadata(val: Any) -> Any:
    """Recursively freeze metadata to ensure sealed immutability."""
    if val is None or isinstance(val, (int, float, str, bytes, bool)):
        return val
    if isinstance(val, Mapping):
        return MappingProxyType({str(k): freeze_metadata(v) for k, v in val.items()})
    if isinstance(val, (list, tuple)):
        return tuple(freeze_metadata(v) for v in val)
    if isinstance(val, (set, frozenset)):
        return frozenset(freeze_metadata(v) for v in val)
    return val


def unfreeze_metadata(val: Any) -> Any:
    """Deep convert frozen metadata back to plain dicts/lists for JSON serialization."""
    if isinstance(val, Mapping):
        return {str(k): unfreeze_metadata(v) for k, v in val.items()}
    if isinstance(val, (list, tuple)):
        return [unfreeze_metadata(v) for v in val]
    if isinstance(val, (set, frozenset)):
        return sorted([unfreeze_metadata(v) for v in val])
    return val


@dataclass(frozen=True, slots=True)
class HarvestRecord:
    """An individual file ingested into the autopoietic archive."""

    relative_path: str
    sha256: str
    byte_size: int
    file_type: str
    metadata: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "metadata", freeze_metadata(self.metadata))

    def to_dict(self) -> dict[str, Any]:
        return {
            "relative_path": self.relative_path,
            "sha256": self.sha256,
            "byte_size": self.byte_size,
            "file_type": self.file_type,
            "metadata": unfreeze_metadata(self.metadata),
        }


def compute_merkle_root_v1(sorted_records: Sequence[HarvestRecord]) -> str:
    """Legacy v1 unseparated sequential digest (retained for backward compatibility)."""
    hasher = hashlib.sha256()
    for rec in sorted_records:
        hasher.update(rec.relative_path.encode("utf-8"))
        hasher.update(rec.sha256.encode("utf-8"))
        hasher.update(str(rec.byte_size).encode("utf-8"))
    return hasher.hexdigest()


def compute_record_leaf_v2(rec: HarvestRecord) -> bytes:
    """Length-delimited, unambiguous leaf commitment over path, digest, type, size, and metadata."""
    path_bytes = rec.relative_path.encode("utf-8")
    type_bytes = rec.file_type.encode("utf-8")
    meta_json = json.dumps(
        unfreeze_metadata(rec.metadata),
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    ).encode("utf-8")
    leaf_hasher = hashlib.sha256()
    leaf_hasher.update(b"HARVEST_LEAF_V2\x00")
    leaf_hasher.update(struct.pack(">I", len(path_bytes)))
    leaf_hasher.update(path_bytes)
    leaf_hasher.update(rec.sha256.encode("ascii"))
    leaf_hasher.update(struct.pack(">I", len(type_bytes)))
    leaf_hasher.update(type_bytes)
    leaf_hasher.update(struct.pack(">Q", rec.byte_size))
    leaf_hasher.update(struct.pack(">I", len(meta_json)))
    leaf_hasher.update(meta_json)
    return leaf_hasher.digest()


def compute_merkle_root_v2(sorted_records: Sequence[HarvestRecord]) -> str:
    """Binary Merkle tree root over unambiguous v2 record leaves."""
    if not sorted_records:
        return hashlib.sha256(b"HARVEST_EMPTY_ROOT_V2\x00").hexdigest()
    leaves = [compute_record_leaf_v2(rec) for rec in sorted_records]
    current_level = leaves
    while len(current_level) > 1:
        next_level: list[bytes] = []
        for i in range(0, len(current_level), 2):
            if i + 1 < len(current_level):
                node_hash = hashlib.sha256(
                    b"HARVEST_NODE_V2\x00" + current_level[i] + current_level[i + 1]
                ).digest()
            else:
                node_hash = hashlib.sha256(
                    b"HARVEST_ODD_V2\x00" + current_level[i]
                ).digest()
            next_level.append(node_hash)
        current_level = next_level
    return current_level[0].hex()


__all__ = [
    "HarvestRecord",
    "freeze_metadata",
    "unfreeze_metadata",
    "compute_merkle_root_v1",
    "compute_merkle_root_v2",
    "compute_record_leaf_v2",
]
