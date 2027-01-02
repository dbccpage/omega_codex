"""Pure domain models for F6 External Paper / arXiv / Zenodo / Lean / Rust Ingestion.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
import re
from typing import Any, Dict, Tuple

ALLOWED_INGEST_SCHEMES = frozenset({"arxiv", "zenodo", "doi", "url", "local_file"})
EXTERNAL_URI_SCHEMES = frozenset({"zenodo", "arxiv", "doi", "url"})
DOI_PATTERN = re.compile(r"^10\.\d{4,9}/[-._;()/:A-Za-z0-9]+$")
SHA256_HEX_PATTERN = re.compile(r"^[0-9a-f]{64}$")

BLOB_TRUNCATION_THRESHOLD_BYTES = 256 * 1024
BLOB_HEAD_EXCERPT_BYTES = 8 * 1024


class ModalityRightsStatus(str, Enum):
    OPEN_LICENSE = "OPEN_LICENSE"
    PERMISSION_GRANTED = "PERMISSION_GRANTED"
    METADATA_ONLY = "METADATA_ONLY"
    UNKNOWN = "UNKNOWN"


class DisclosureTerms(str, Enum):
    PUBLIC = "PUBLIC"
    PRIVATE_IDEA = "PRIVATE_IDEA"
    RESTRICTED = "RESTRICTED"


class LocalContributionRole(str, Enum):
    CITES = "cites"
    IMPORTS = "imports"
    ADAPTS = "adapts"
    COMPARES = "compares"
    INDEPENDENTLY_REPRODUCES = "independently_reproduces"


@dataclass(frozen=True)
class RightsPolicy:
    """Modality-specific reuse rights (PROSE, CODE, DATA) and disclosure terms."""

    prose_rights: str = ModalityRightsStatus.UNKNOWN.value
    code_rights: str = ModalityRightsStatus.UNKNOWN.value
    data_rights: str = ModalityRightsStatus.UNKNOWN.value
    disclosure_terms: str = DisclosureTerms.PUBLIC.value
    license_note: str = ""

    def allows_body_copy(self, modality: str) -> bool:
        if self.disclosure_terms.upper() == DisclosureTerms.RESTRICTED.value:
            return False
        key = modality.strip().lower()
        if key == "code":
            status = self.code_rights.upper()
        elif key == "data":
            status = self.data_rights.upper()
        elif key == "prose":
            status = self.prose_rights.upper()
        else:
            return False
        return status in (
            ModalityRightsStatus.OPEN_LICENSE.value,
            ModalityRightsStatus.PERMISSION_GRANTED.value,
        )

    @staticmethod
    def resolve_modality(source_kind: str = "text") -> str:
        kind = source_kind.strip().lower()
        if kind in ("lean", "rust", "python", "code", "script"):
            return "code"
        if kind in ("data", "csv", "tsv", "json", "yaml", "yml", "dataset"):
            return "data"
        if kind in ("text", "prose", "arxiv_tex", "tex", "markdown", "zenodo_md", "pdf", "md", "txt"):
            return "prose"
        return "unknown"

    def is_metadata_only(self, source_kind: str = "text") -> bool:
        return not self.allows_body_copy(self.resolve_modality(source_kind))

    def allows_public_export(self, source_kind: str = "text") -> bool:
        if self.disclosure_terms.upper() in (
            DisclosureTerms.RESTRICTED.value,
            DisclosureTerms.PRIVATE_IDEA.value,
        ):
            return False
        return not self.is_metadata_only(source_kind)

    def to_dict(self, *, source_kind: str = "text") -> Dict[str, Any]:
        modality = self.resolve_modality(source_kind)
        return {
            "prose_rights": self.prose_rights,
            "code_rights": self.code_rights,
            "data_rights": self.data_rights,
            "disclosure_terms": self.disclosure_terms,
            "license_note": self.license_note,
            "source_modality": modality,
            "metadata_only": self.is_metadata_only(source_kind),
            "public_export_allowed": self.allows_public_export(source_kind),
        }


@dataclass(frozen=True)
class ExternalWork:
    """Distinct bibliographic work identity independent of file digest."""

    work_id: str
    title: str
    original_creators: Tuple[str, ...]
    preferred_credit: str = ""
    canonical_uri: str = ""


@dataclass(frozen=True)
class ExternalEdition:
    """Specific published version, DOI, or repository commit of an ExternalWork."""

    edition_id: str
    work_id: str
    version_or_commit: str
    source_sha256: str = ""


@dataclass(frozen=True)
class ExternalResult:
    """Individual theorem, chapter, or claim within an ExternalEdition."""

    result_id: str
    work_id: str
    edition_id: str
    pinpoint_citation: str
    result_creators: Tuple[str, ...]
    title: str = ""
    local_contribution_role: str = LocalContributionRole.CITES.value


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

    attach_to: str | None = None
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
    allow_unplaced: bool = False
    external_work: ExternalWork | None = None
    external_edition: ExternalEdition | None = None
    external_result: ExternalResult | None = None
    rights_policy: RightsPolicy | None = None
    local_contribution_role: str = LocalContributionRole.CITES.value
    local_contributors: Tuple[str, ...] = ()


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
    "DisclosureTerms",
    "EXTERNAL_URI_SCHEMES",
    "ExternalEdition",
    "ExternalResult",
    "ExternalWork",
    "IngestError",
    "IngestSourceRequest",
    "IngestionProposal",
    "LocalContributionRole",
    "ModalityRightsStatus",
    "ParsedSourceDecomposition",
    "RightsPolicy",
    "SHA256_HEX_PATTERN",
]
