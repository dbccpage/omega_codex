"""Pure domain DTOs for full corpus snapshots, Atlas documents, and ingest receipts."""

from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass, field, fields

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models.relvars import (
    BucketCode,
    EdgeKind,
    ReadinessColor,
    Sha256Digest,
    SourceBucket,
    StageKey,
    StatusDetail,
)


def _require_strict_nonneg_int(value: object, field_name: str) -> int:
    if type(value) is not int or value < 0:
        raise ValueError(f"{field_name} must be a non-negative int (got {value!r})")
    return value


def _require_nonempty_str(value: object, field_name: str) -> str:
    if not isinstance(value, str) or not value:
        raise ValueError(f"{field_name} must be a non-empty str")
    return value


@dataclass(frozen=True, slots=True)
class AtlasFileDescriptor:
    """Descriptor and content digest for one top-level atlas/ document."""

    rel_path: str
    media_kind: str
    byte_size: int
    content_sha256: Sha256Digest

    def __post_init__(self) -> None:
        _require_nonempty_str(self.rel_path, "rel_path")
        _require_nonempty_str(self.media_kind, "media_kind")
        _require_strict_nonneg_int(self.byte_size, "byte_size")


@dataclass(frozen=True, slots=True)
class CorpusNodeRecord:
    """Normalized representation of a single derivation DAG node."""

    dag_id: str
    node_code: str
    title: str
    statement: str
    stage_key: StageKey
    source_layer: str
    bucket_code: BucketCode
    source_bucket: SourceBucket
    status_detail: StatusDetail
    readiness_color: ReadinessColor
    rationale: str

    def __post_init__(self) -> None:
        _require_nonempty_str(self.dag_id, "dag_id")
        _require_nonempty_str(self.node_code, "node_code")
        _require_nonempty_str(self.title, "title")
        _require_nonempty_str(self.statement, "statement")
        _require_nonempty_str(self.source_layer, "source_layer")


@dataclass(frozen=True, slots=True)
class CorpusEdgeRecord:
    """Normalized typed DAG edge."""

    parent_dag_id: str
    child_dag_id: str
    edge_kind: EdgeKind

    def __post_init__(self) -> None:
        _require_nonempty_str(self.parent_dag_id, "parent_dag_id")
        _require_nonempty_str(self.child_dag_id, "child_dag_id")
        if self.parent_dag_id == self.child_dag_id:
            raise ValueError(f"Self-loop edge rejected on {self.parent_dag_id!r}")


@dataclass(frozen=True, slots=True)
class CorpusTermRecord:
    """Cataloged Term identity mapped into codex_studio.term."""

    term_id: str
    defining_dag_id: str

    def __post_init__(self) -> None:
        _require_nonempty_str(self.term_id, "term_id")
        _require_nonempty_str(self.defining_dag_id, "defining_dag_id")


@dataclass(frozen=True, slots=True)
class CorpusTermLinkRecord:
    """Link tying a DAG node to a Term via holds_on or supplies_terms."""

    dag_id: str
    term_id: str
    role_kind: str

    def __post_init__(self) -> None:
        _require_nonempty_str(self.dag_id, "dag_id")
        _require_nonempty_str(self.term_id, "term_id")
        if self.role_kind not in ("holds_on", "supplies_terms"):
            raise ValueError(f"Invalid role_kind: {self.role_kind!r}")


@dataclass(frozen=True, slots=True)
class CorpusObligationRecord:
    """Explicit open obligation derived from node status_detail."""

    obligation_id: str
    dag_id: str
    deficit_kind: str
    blocking_reason: str
    priority_rank: int

    def __post_init__(self) -> None:
        _require_nonempty_str(self.obligation_id, "obligation_id")
        _require_nonempty_str(self.dag_id, "dag_id")
        _require_nonempty_str(self.deficit_kind, "deficit_kind")
        _require_nonempty_str(self.blocking_reason, "blocking_reason")
        if type(self.priority_rank) is not int or self.priority_rank < 1:
            raise ValueError("priority_rank must be an int >= 1")


@dataclass(frozen=True, slots=True)
class CorpusProofAnchorRecord:
    """Lean or Rust proof/witness anchor extracted from node metadata."""

    anchor_id: str
    dag_id: str
    anchor_kind: str
    target_ref: str
    locator_sha256: Sha256Digest

    def __post_init__(self) -> None:
        _require_nonempty_str(self.anchor_id, "anchor_id")
        _require_nonempty_str(self.dag_id, "dag_id")
        if self.anchor_kind not in ("lean4", "rust", "python", "paper"):
            raise ValueError(f"Invalid anchor_kind: {self.anchor_kind!r}")
        _require_nonempty_str(self.target_ref, "target_ref")


@dataclass(frozen=True, slots=True)
class CorpusArtifactRecord:
    """Node artifact with deterministic content and transitive closure SHA-256."""

    artifact_id: str
    dag_id: str
    artifact_kind: str
    content_sha256: Sha256Digest
    closure_sha256: Sha256Digest
    toolchain_sha256: Sha256Digest


@dataclass(frozen=True, slots=True)
class CorpusSnapshot:
    """Complete deterministic snapshot ready for SCD Type 2 database ingestion."""

    toolchain_sha256: Sha256Digest
    nodes: tuple[CorpusNodeRecord, ...]
    edges: tuple[CorpusEdgeRecord, ...]
    terms: tuple[CorpusTermRecord, ...]
    term_links: tuple[CorpusTermLinkRecord, ...]
    obligations: tuple[CorpusObligationRecord, ...]
    proof_anchors: tuple[CorpusProofAnchorRecord, ...]
    artifacts: tuple[CorpusArtifactRecord, ...]
    atlas_documents: tuple[AtlasFileDescriptor, ...]
    stage_mapping_version: str = "provisional-v1"
    snapshot_sha256: Sha256Digest = field(init=False)

    def __post_init__(self) -> None:
        payload = {"schema": "codex_studio.snapshot.v2"}
        for definition in fields(self):
            if definition.name != "snapshot_sha256":
                payload[definition.name] = getattr(self, definition.name)
        raw = json.dumps(
            payload, default=asdict, sort_keys=True, separators=(",", ":"), ensure_ascii=True
        ).encode("ascii")
        object.__setattr__(self, "snapshot_sha256", Sha256Digest(hashlib.sha256(raw).hexdigest()))


@dataclass(frozen=True, slots=True)
class IngestReceipt:
    """Recorded counts and idempotency status returned after corpus ingestion."""

    rev_seq: int
    snapshot_sha256: Sha256Digest
    reused_existing_rev: bool
    node_count: int
    edge_count: int
    term_count: int
    atlas_file_count: int
    rows_inserted: int
    rows_closed: int

    def __post_init__(self) -> None:
        _require_strict_nonneg_int(self.rev_seq, "rev_seq")
        if type(self.reused_existing_rev) is not bool:
            raise TypeError("reused_existing_rev must be bool")
        _require_strict_nonneg_int(self.node_count, "node_count")
        _require_strict_nonneg_int(self.edge_count, "edge_count")
        _require_strict_nonneg_int(self.term_count, "term_count")
        _require_strict_nonneg_int(self.atlas_file_count, "atlas_file_count")
        _require_strict_nonneg_int(self.rows_inserted, "rows_inserted")
        _require_strict_nonneg_int(self.rows_closed, "rows_closed")


@dataclass(frozen=True, slots=True)
class CorpusParitySummary:
    """Live database parity counts across DAG, Terms, obligations, and atlas."""

    node_count: int
    edge_count: int
    term_count: int
    term_link_count: int
    atlas_file_count: int
    open_obligation_count: int
    derived_count: int
    owed_count: int
    imagined_count: int

    def __post_init__(self) -> None:
        _require_strict_nonneg_int(self.node_count, "node_count")
        _require_strict_nonneg_int(self.edge_count, "edge_count")
        _require_strict_nonneg_int(self.term_count, "term_count")
        _require_strict_nonneg_int(self.term_link_count, "term_link_count")
        _require_strict_nonneg_int(self.atlas_file_count, "atlas_file_count")
        _require_strict_nonneg_int(self.open_obligation_count, "open_obligation_count")
        _require_strict_nonneg_int(self.derived_count, "derived_count")
        _require_strict_nonneg_int(self.owed_count, "owed_count")
        _require_strict_nonneg_int(self.imagined_count, "imagined_count")
