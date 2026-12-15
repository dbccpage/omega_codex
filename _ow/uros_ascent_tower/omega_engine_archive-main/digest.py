"""Content digests for the FSR retriever.

STORY-001-004. All digests come from `omega_hashes`, the repo's canonical BLAKE3
surface (pure-Python backend, no pip dependency, verified against the official
BLAKE3 vectors). The previous implementation called `hashlib.sha256` directly at
four sites while that surface already existed -- a DRY violation and a second,
bespoke digest scheme.

Layout follows the house style in `omega_engine/crates/omega_homological/src/hashing.rs`:
an ASCII domain tag with the version INSIDE the tag, then u64 LITTLE-ENDIAN
length fields, full width, no truncation. A separate "u32 version field" is NOT
the convention here.
"""

from __future__ import annotations

import sys
from pathlib import Path

# omega_retrieval/digest.py -> omega_retrieval -> omega_engine_py
_PY_ROOT = Path(__file__).resolve().parents[1]
if str(_PY_ROOT) not in sys.path:
    sys.path.insert(0, str(_PY_ROOT))

from omega_hashes.api import blake3_hex  # noqa: E402

TAG_LOCUS = b"OMEGA.FsrLocus.v1"
TAG_LEAF = b"OMEGA.FsrLeaf.v1"
TAG_NODE = b"OMEGA.FsrNode.v1"
TAG_SNAPSHOT = b"OMEGA.FsrSnapshot.v1"


def _u64(n: int) -> bytes:
    return int(n).to_bytes(8, "little", signed=False)


def _framed(tag: bytes, parts: list[bytes]) -> str:
    """tag || u64(len(parts)) || for each: u64(len(p)) || p  -- order-sensitive."""
    buf = bytearray(tag)
    buf += _u64(len(parts))
    for p in parts:
        buf += _u64(len(p))
        buf += p
    return blake3_hex(bytes(buf))


def locus_digest(content: bytes) -> str:
    """Digest of a locus' RAW BYTES, so editing a file body moves the index."""
    return _framed(TAG_LOCUS, [content])


def leaf_digest(entries: list[tuple[str, str]]) -> str:
    """entries = [(uri, content_digest), ...]. Order is load-bearing."""
    parts: list[bytes] = []
    for uri, cdig in entries:
        parts.append(uri.encode("utf-8"))
        parts.append(cdig.encode("ascii"))
    return _framed(TAG_LEAF, parts)


def node_digest(child_digests: list[str]) -> str:
    """Merkle fold over children. Order is load-bearing (not sorted)."""
    return _framed(TAG_NODE, [d.encode("ascii") for d in child_digests])


def snapshot_digest(root_digest: str, estate_root: str) -> str:
    """Binds the snapshot to the ESTATE ROOT it was built for (STORY-001-003)."""
    return _framed(
        TAG_SNAPSHOT, [root_digest.encode("ascii"), estate_root.encode("utf-8")]
    )
