"""Pure domain entities for the Omega Codex Reader snapshot aggregate."""

from __future__ import annotations

from dataclasses import dataclass

from .value_objects import GitRevision, PlaceGroup, StatusCategory


@dataclass(frozen=True)
class TermRecord:
    term_name: str
    supplier_claim_id: str


@dataclass(frozen=True)
class ClaimRecord:
    id: str
    code: str
    title: str
    statement: str
    bucket: str
    status_detail: str
    status_category: StatusCategory
    is_open_obligation: bool
    layer: str
    place: str
    holds_on: tuple[str, ...]
    defines_terms: tuple[str, ...]
    statement_sha256: str
    metadata: dict[str, object]


@dataclass(frozen=True)
class EdgeRecord:
    ordinal: int
    from_id: str
    to_id: str
    kind: str
    is_deductive: bool
    note: str


@dataclass(frozen=True)
class EvidenceRecord:
    ordinal: int
    claim_id: str
    role: str
    raw_ref: str
    resolved_path: str | None
    fragment: str | None
    symbol: str | None
    annotation: str | None
    path_exists: bool


@dataclass(frozen=True)
class BlobRecord:
    git_blob: str
    byte_size: int
    content_type: str
    storage_key: str | None
    body_omitted: bool
    head_excerpt: str | None
    head_excerpt_lines: int
    sample_path: str


@dataclass(frozen=True)
class TrackedFileRecord:
    path: str
    git_mode: str
    git_blob: str
    bytes: int
    topic: str
    kind: str
    preferred_path: str
    same_blob_paths: int
    owner_ids: tuple[str, ...]
    previous_paths: tuple[str, ...]


@dataclass(frozen=True)
class RungRecord:
    rung_key: str
    rung_order: int
    name: str
    about: str
    exit_test: str
    status: str
    forced_summary: str
    admitted_summary: str
    missing_summary: str


@dataclass(frozen=True)
class ReadingStepRecord:
    rung: str
    step_in_rung: int
    dag_id: str
    caption: str
    price_or_result_on_terms: str
    rung_section: str
    open_obligations_in_closure: tuple[str, ...]
    input_closure_dag_ids: tuple[str, ...]
    priced_intermediate_steps: tuple[dict[str, str], ...]
    direct_terms_and_suppliers: tuple[tuple[str, str], ...]
    inherited_terms_and_suppliers: tuple[tuple[str, str], ...]
    ledger_gap: str
    remaining_obligation: str


@dataclass(frozen=True)
class RungMicroStepRecord:
    rung: str
    row_ordinal: int
    section: str
    dag_id: str
    step_in_record: int
    step_label: str
    price: str
    direct_terms: str
    dag_status: str


@dataclass(frozen=True)
class OpenObligationRecord:
    dag_id: str
    place: str
    place_group: PlaceGroup
    dag_status: str
    status_category: StatusCategory
    title: str
    statement: str
    source_documents: tuple[str, ...]
    local_followup: str


@dataclass(frozen=True)
class ClaimMapLinkRecord:
    ordinal: int
    dag_id: str
    ledger_claim_id: str
    link_strength: str
    ledger_status: str
    ledger_lines: str
    has_atlas_prose: bool
    atlas_prose_lines: tuple[int, ...]


@dataclass(frozen=True)
class AtlasPassageRecord:
    source_line: int
    heading: str
    body: str


@dataclass(frozen=True)
class AtlasSectionRecord:
    ordinal: int
    level: int
    anchor: str
    heading: str
    line_start: int
    line_end: int
    body: str
    referenced_ids: tuple[str, ...]


@dataclass(frozen=True)
class ChangelogEntryRecord:
    ordinal: int
    heading: str
    line_start: int
    body: str
    referenced_ids: tuple[str, ...]


@dataclass(frozen=True)
class ProvenanceEntryRecord:
    ordinal: int
    current_path: str
    source_path: str
    sha256: str
    size_bytes: int
    edited_after_copy: bool
    category: str


@dataclass(frozen=True)
class TfqmRecord:
    ordinal: int
    source_revision: str
    record_type: str
    record_id: str
    stage: str
    status: str
    joint_inputs: tuple[str, ...]
    output_id: str
    summary: str


@dataclass(frozen=True)
class WallAssetRecord:
    asset_key: str
    title: str
    rung: str | None
    media_type: str
    byte_size: int
    storage_key: str
    source_path: str


@dataclass(frozen=True)
class SnapshotBundle:
    revision: GitRevision
    claim_map_revision: str | None
    preferred_path_rule: str
    terms: tuple[TermRecord, ...]
    claims: tuple[ClaimRecord, ...]
    edges: tuple[EdgeRecord, ...]
    evidence: tuple[EvidenceRecord, ...]
    blobs: tuple[BlobRecord, ...]
    files: tuple[TrackedFileRecord, ...]
    rungs: tuple[RungRecord, ...]
    reading_steps: tuple[ReadingStepRecord, ...]
    rung_micro_steps: tuple[RungMicroStepRecord, ...]
    open_obligations: tuple[OpenObligationRecord, ...]
    claim_map_links: tuple[ClaimMapLinkRecord, ...]
    atlas_passages: tuple[AtlasPassageRecord, ...]
    atlas_sections: tuple[AtlasSectionRecord, ...]
    changelog_entries: tuple[ChangelogEntryRecord, ...]
    provenance_entries: tuple[ProvenanceEntryRecord, ...]
    tfqm_records: tuple[TfqmRecord, ...]
    wall_assets: tuple[WallAssetRecord, ...]
    tfqm_migration_markdown: str
    atlas_readme_markdown: str
