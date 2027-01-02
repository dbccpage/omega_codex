"""Domain value objects for corpus sections, chunks, classification, and export summaries."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from ..rop import AtlasErrorCode, Err, Ok, Refusal, Result
from .identifiers import Sha256Digest, SnapshotRevision

V2_EXPORT_KINDS: tuple[str, ...] = (
    "subject_systems",
    "edge_transitions",
    "edge_terms_docs",
    "artifact_locators",
    "gate_receipts",
    "storage_objects",
)


@dataclass(frozen=True)
class SourceClassification:
    """5-tuple classification of a tracked source file."""

    source_category: str
    role: str
    edition: str
    file_status: str
    disposition: str

    def as_tuple(self) -> tuple[str, str, str, str, str]:
        return (
            self.source_category,
            self.role,
            self.edition,
            self.file_status,
            self.disposition,
        )


@dataclass(frozen=True)
class MarkdownSection:
    """Structured Markdown heading section with exact 1-based line span."""

    heading_path: tuple[str, ...]
    heading: str
    line_span: tuple[int, int]
    body: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "heading_path": list(self.heading_path),
            "heading": self.heading,
            "line_span": [self.line_span[0], self.line_span[1]],
            "body": self.body,
        }


@dataclass(frozen=True)
class BoundedChunk:
    """Line- and indentation-preserving retrieval chunk within word budget."""

    body: str
    line_span: tuple[int, int]
    is_continuation: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "body": self.body,
            "line_span": [self.line_span[0], self.line_span[1]],
            "is_continuation": self.is_continuation,
        }


@dataclass(frozen=True)
class SectionClaimClassification:
    """Conservative claim classification separating asserted vs mentioned claims."""

    document_owner_claims: tuple[str, ...]
    asserted_claims: tuple[str, ...]
    mentioned_claims: tuple[str, ...]
    section_status: str

    def as_tuple(self) -> tuple[list[str], list[str], list[str], str]:
        return (
            list(self.document_owner_claims),
            list(self.asserted_claims),
            list(self.mentioned_claims),
            self.section_status,
        )


@dataclass(frozen=True)
class ExportSummary:
    """Validated export_summary.json contract binding revision, counts, and SHA-256 digests."""

    snapshot_revision: SnapshotRevision
    declared_input_scope: str
    total_result_cards: int
    total_exported_sections: int
    total_exported_chunks: int
    manifest_rows: int
    result_cards_jsonl_sha256: Sha256Digest
    sections_jsonl_sha256: Sha256Digest
    chunks_jsonl_sha256: Sha256Digest
    manifest_jsonl_sha256: Sha256Digest
    raw: dict[str, Any]
    v2_sha256: dict[str, Sha256Digest] = field(default_factory=dict)

    @classmethod
    def from_dict(cls, data: Any) -> Result["ExportSummary", Refusal]:
        if not isinstance(data, dict):
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "export_summary.json must be a mapping"))

        snap_raw = data.get("snapshot_revision", "")
        snap_res = SnapshotRevision.parse(snap_raw) if isinstance(snap_raw, str) else Err(
            Refusal(AtlasErrorCode.INVALID_REVISION, f"Invalid snapshot_revision in export_summary.json: {snap_raw!r}")
        )
        if snap_res.is_err:
            return Err(
                Refusal(
                    AtlasErrorCode.INVALID_REVISION,
                    f"Invalid snapshot_revision in export_summary.json: {snap_raw!r}",
                )
            )

        sha_keys = (
            "result_cards_jsonl_sha256",
            "sections_jsonl_sha256",
            "chunks_jsonl_sha256",
            "manifest_jsonl_sha256",
        )
        digests: dict[str, Sha256Digest] = {}
        for key in sha_keys:
            res = Sha256Digest.parse(data.get(key), field_name=key)
            if res.is_err:
                return Err(res.unwrap_err())
            digests[key] = res.unwrap()

        raw_v2 = data.get("v2_sha256")
        v2_digests: dict[str, Sha256Digest] = {}
        if raw_v2 is not None:
            if not isinstance(raw_v2, dict):
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "v2_sha256 in export_summary.json must be a mapping"))
            for kind_key, digest_val in raw_v2.items():
                if kind_key not in V2_EXPORT_KINDS:
                    return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Unknown v2_sha256 kind: {kind_key!r}"))
                d_res = Sha256Digest.parse(digest_val, field_name=f"v2_sha256.{kind_key}")
                if d_res.is_err:
                    return Err(d_res.unwrap_err())
                v2_digests[str(kind_key)] = d_res.unwrap()

        count_keys = (
            "total_result_cards",
            "total_exported_sections",
            "total_exported_chunks",
            "manifest_rows",
        )
        for key in count_keys:
            val = data.get(key)
            if type(val) is not int or val < 0:
                return Err(Refusal(AtlasErrorCode.EXPORT_ROW_COUNT_MISMATCH, f"Missing or invalid {key}"))

        return Ok(
            cls(
                snapshot_revision=snap_res.unwrap(),
                declared_input_scope=str(data.get("declared_input_scope", "")),
                total_result_cards=data["total_result_cards"],
                total_exported_sections=data["total_exported_sections"],
                total_exported_chunks=data["total_exported_chunks"],
                manifest_rows=data["manifest_rows"],
                result_cards_jsonl_sha256=digests["result_cards_jsonl_sha256"],
                sections_jsonl_sha256=digests["sections_jsonl_sha256"],
                chunks_jsonl_sha256=digests["chunks_jsonl_sha256"],
                manifest_jsonl_sha256=digests["manifest_jsonl_sha256"],
                raw=dict(data),
                v2_sha256=v2_digests,
            )
        )
