"""Pure domain models for F6 External Paper / arXiv / Zenodo / Lean / Rust Ingestion.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Any, Dict, Tuple

ALLOWED_INGEST_SCHEMES = frozenset({"arxiv", "zenodo", "doi", "url", "local_file"})
EXTERNAL_URI_SCHEMES = frozenset({"zenodo", "arxiv", "doi", "url"})
DOI_PATTERN = re.compile(r"^10\.\d{4,9}/[-._;()/:A-Za-z0-9]+$")
SHA256_HEX_PATTERN = re.compile(r"^[0-9a-f]{64}$")

BLOB_TRUNCATION_THRESHOLD_BYTES = 256 * 1024
BLOB_HEAD_EXCERPT_BYTES = 8 * 1024


@dataclass(frozen=True)
class IngestError:
    """Typed failure record for fail-closed external ingestion."""

    code: str
    message: str
    http_status: int = 422
    details: Dict[str, Any] = field(default_factory=dict)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.code, self.message, self.http_status, self.details) == (
            other.code,
            other.message,
            other.http_status,
            other.details,
        )


@dataclass(frozen=True)
class BlobStorageRecord:
    """SHA-256 CAS storage metadata envelope enforcing E6 >256 KB truncation."""

    storage_key: str
    content_sha256: str
    byte_size: int
    body_omitted: bool
    is_truncated: bool
    head_excerpt: str

    def __post_init__(self) -> None:
        if not self.storage_key.strip():
            raise ValueError("storage_key cannot be empty")
        if SHA256_HEX_PATTERN.match(self.content_sha256) is None:
            raise ValueError("content_sha256 must be 64-char lowercase hex")
        if type(self.byte_size) is not int or self.byte_size < 0:
            raise ValueError("byte_size must be a non-negative integer")
        if len(self.head_excerpt.encode("utf-8")) > BLOB_HEAD_EXCERPT_BYTES:
            raise ValueError("head_excerpt exceeds 8192 UTF-8 bytes")

    def to_dict(self) -> Dict[str, Any]:
        return {
            "storage_key": self.storage_key,
            "content_sha256": self.content_sha256,
            "byte_size": self.byte_size,
            "body_omitted": self.body_omitted,
            "is_truncated": self.is_truncated,
            "head_excerpt": self.head_excerpt,
        }


@dataclass(frozen=True)
class ParsedSourceDecomposition:
    """Deterministic offline extraction of terms, theorems, subjects, and defects."""

    title: str
    summary: str
    extracted_text: str
    embedding_text_sha256: str
    source_kind: str
    defines_terms: Tuple[str, ...]
    holds_on: Tuple[str, ...]
    theorems: Tuple[str, ...]
    rust_tests: Tuple[str, ...]
    detected_scheme: str
    detected_identifier: str
    detected_uri: str
    lean_module: str = ""
    rust_crate: str = "checks_g03"
    rust_target: str = "external_check"
    defect_notes: Tuple[str, ...] = ()
    subject_hints: Tuple[str, ...] = ()


@dataclass(frozen=True)
class IngestSourceRequest:
    """Input request for ingesting an external paper, Lean module, or Rust check."""

    attach_to: str
    source_path: str | None = None
    scheme: str | None = None
    identifier: str | None = None
    uri: str | None = None
    media_type: str | None = None
    filename: str | None = None
    content: str | None = None
    raw_bytes: bytes | None = None
    content_sha256: str | None = None
    snapshot_revision: int | str | None = None
    authority_effect: str = "None"
    requested_bucket: str | None = None
    requested_gate_status: str | None = None
    workspace_root: str | None = None


@dataclass(frozen=True)
class IngestionProposal:
    """Quarantined candidate decomposition staged behind F3 fail-closed gate."""

    proposal_id: str
    source_sha256: str
    new_nodes: Tuple[Dict[str, Any], ...]
    new_edges: Tuple[Dict[str, Any], ...]
    embedding_text_sha256: str
    deduplicated: bool
    triage_reused: bool
    storage_object: Dict[str, Any]
    authority_effect: str = "None"
    triage_status: str = "QUARANTINED_UNVERIFIED"
    promotion_status: str = "QUARANTINED_UNVERIFIED"
    defect_notes: Tuple[str, ...] = ()
    snapshot_seq: int = 1

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")
        if self.triage_status in ("APPROVED", "LEGACY_UNATTESTED"):
            raise ValueError("Ingested proposal cannot be APPROVED or LEGACY_UNATTESTED")

    def to_dict(self) -> Dict[str, Any]:
        return {
            "proposal_id": self.proposal_id,
            "source_sha256": self.source_sha256,
            "snapshot_seq": self.snapshot_seq,
            "authority_effect": self.authority_effect,
            "triage_status": self.triage_status,
            "promotion_status": self.promotion_status,
            "new_nodes": [dict(n) for n in self.new_nodes],
            "new_edges": [dict(e) for e in self.new_edges],
            "embedding_text_sha256": self.embedding_text_sha256,
            "deduplicated": self.deduplicated,
            "triage_reused": self.triage_reused,
            "storage_object": dict(self.storage_object),
            "blob_record": dict(self.storage_object),
            "defect_notes": list(self.defect_notes),
        }


__all__ = [
    "ALLOWED_INGEST_SCHEMES",
    "BLOB_HEAD_EXCERPT_BYTES",
    "BLOB_TRUNCATION_THRESHOLD_BYTES",
    "BlobStorageRecord",
    "DOI_PATTERN",
    "EXTERNAL_URI_SCHEMES",
    "IngestError",
    "IngestSourceRequest",
    "IngestionProposal",
    "ParsedSourceDecomposition",
    "SHA256_HEX_PATTERN",
]
