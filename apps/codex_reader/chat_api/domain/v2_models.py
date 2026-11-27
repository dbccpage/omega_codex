"""Pure domain models, ROP Result, and error taxonomy for DAG v2 HTTP/RPC endpoints."""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
import hashlib
import json
import math
from typing import Any, Callable, Generic, Mapping, TypeVar, Union


def serialize_canonical_json(payload: Mapping[str, Any]) -> str:
    """Serialize envelope dicts with deterministic compact JSON used by both budget accounting and HTTP."""
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)

T = TypeVar("T")
U = TypeVar("U")
E = TypeVar("E")
F = TypeVar("F")


@dataclass(frozen=True)
class Ok(Generic[T]):
    value: T

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.value == other.value

    def is_ok(self) -> bool:
        return True

    def is_err(self) -> bool:
        return False

    def map(self, fn: Callable[[T], U]) -> Result[U, E]:
        return Ok(fn(self.value))

    def and_then(self, fn: Callable[[T], Result[U, E]]) -> Result[U, E]:
        return fn(self.value)


@dataclass(frozen=True)
class Err(Generic[E]):
    error: E

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.error == other.error

    def is_ok(self) -> bool:
        return False

    def is_err(self) -> bool:
        return True

    def map(self, fn: Callable[[T], U]) -> Result[U, E]:
        del fn
        return Err(self.error)

    def and_then(self, fn: Callable[[T], Result[U, E]]) -> Result[U, E]:
        del fn
        return Err(self.error)


Result = Union[Ok[T], Err[E]]


class ApiErrorCode(str, Enum):
    VALIDATION_ERROR = "VALIDATION_ERROR"
    PAYLOAD_TOO_LARGE = "PAYLOAD_TOO_LARGE"
    NOT_FOUND = "NOT_FOUND"
    OPTIMISTIC_CONCURRENCY_MISMATCH = "OPTIMISTIC_CONCURRENCY_MISMATCH"
    LEASE_CONFLICT = "LEASE_CONFLICT"
    GATE_BLOCKED = "GATE_BLOCKED"
    RATE_LIMITED = "RATE_LIMITED"
    INTERNAL_ERROR = "INTERNAL_ERROR"


@dataclass(frozen=True)
class ApiError:
    code: ApiErrorCode
    message: str
    http_status: int
    details: dict[str, object] | None = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.code, self.message, self.http_status, self.details) == (
            other.code,
            other.message,
            other.http_status,
            other.details,
        )

    def to_dict(self) -> dict[str, object]:
        out: dict[str, object] = {
            "error": self.code.value,
            "message": self.message,
        }
        if self.details is not None:
            out["details"] = self.details
        return out


def parse_strict_int(
    value: object,
    field_name: str,
    *,
    minimum: int | None = None,
) -> Result[int, ApiError]:
    if type(value) is not int:
        return Err(
            ApiError(
                ApiErrorCode.VALIDATION_ERROR,
                f"{field_name} must be an integer",
                400,
            )
        )
    if minimum is not None and value < minimum:
        return Err(
            ApiError(
                ApiErrorCode.VALIDATION_ERROR,
                f"{field_name} must be >= {minimum}",
                400,
            )
        )
    return Ok(value)


def parse_optional_list(
    value: object,
    field_name: str,
) -> Result[list[object] | None, ApiError]:
    if value is None:
        return Ok(None)
    if not isinstance(value, list):
        return Err(
            ApiError(
                ApiErrorCode.VALIDATION_ERROR,
                f"{field_name} must be a list",
                400,
            )
        )
    return Ok(list(value))


def parse_strict_str(
    value: object,
    field_name: str,
    *,
    allow_empty: bool = False,
) -> Result[str, ApiError]:
    if not isinstance(value, str):
        return Err(
            ApiError(
                ApiErrorCode.VALIDATION_ERROR,
                f"{field_name} must be a string",
                400,
            )
        )
    cleaned = value.strip()
    if not allow_empty and not cleaned:
        return Err(
            ApiError(
                ApiErrorCode.VALIDATION_ERROR,
                f"{field_name} must be a non-empty string",
                400,
            )
        )
    return Ok(cleaned)


def estimate_tokens(text: str) -> int:
    return max(1, math.ceil(len(text.split()) * 1.35), math.ceil(len(text.encode("utf-8")) / 4))


def compute_doc_sha256(doc: dict[str, object]) -> str:
    """Compute canonical doc_sha256 matching Rust checks_g03::dag_v2::hash::compute_doc_sha256."""
    payload = {
        "doc_id": doc.get("doc_id", ""),
        "title": doc.get("title", ""),
        "rule_ids": doc.get("rule_ids", []),
        "terms_applied": doc.get("terms_applied", []),
        "rationale": doc.get("rationale", ""),
        "countermodels_and_excluded_scope": doc.get("countermodels_and_excluded_scope", []),
        "witness_locators": doc.get("witness_locators", []),
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


@dataclass(frozen=True)
class GraphOverview:
    schema_version: str
    snapshot_seq: int
    total_nodes: int
    total_edges: int
    buckets: dict[str, int]
    gate_statuses: dict[str, int]
    subject_systems: tuple[dict[str, object], ...]
    nodes: tuple[dict[str, object], ...]
    edges: tuple[dict[str, object], ...]

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.schema_version,
            self.snapshot_seq,
            self.total_nodes,
            self.total_edges,
            self.buckets,
            self.gate_statuses,
            self.subject_systems,
            self.nodes,
            self.edges,
        ) == (
            other.schema_version,
            other.snapshot_seq,
            other.total_nodes,
            other.total_edges,
            other.buckets,
            other.gate_statuses,
            other.subject_systems,
            other.nodes,
            other.edges,
        )


@dataclass(frozen=True)
class NodeDetailV2:
    snapshot_seq: int
    node: dict[str, object]
    outgoing_edges: tuple[dict[str, object], ...]
    incoming_edges: tuple[dict[str, object], ...]
    gate_receipt: dict[str, object] | None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.snapshot_seq,
            self.node,
            self.outgoing_edges,
            self.incoming_edges,
            self.gate_receipt,
        ) == (
            other.snapshot_seq,
            other.node,
            other.outgoing_edges,
            other.incoming_edges,
            other.gate_receipt,
        )


@dataclass(frozen=True)
class EdgeDetailV2:
    snapshot_seq: int
    edge: dict[str, object]
    edge_terms_docs: tuple[dict[str, object], ...]
    from_node: dict[str, object] | None
    to_node: dict[str, object] | None
    gate_receipt: dict[str, object] | None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.snapshot_seq,
            self.edge,
            self.edge_terms_docs,
            self.from_node,
            self.to_node,
            self.gate_receipt,
        ) == (
            other.snapshot_seq,
            other.edge,
            other.edge_terms_docs,
            other.from_node,
            other.to_node,
            other.gate_receipt,
        )


@dataclass(frozen=True)
class PrerequisiteChainResult:
    snapshot_seq: int
    node_id: str
    include_non_deductive: bool
    prerequisite_chain: tuple[str, ...]
    requires: tuple[str, ...]
    enables: tuple[str, ...]
    edges: tuple[dict[str, object], ...]
    motivates_bridges: tuple[dict[str, object], ...]

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.snapshot_seq,
            self.node_id,
            self.include_non_deductive,
            self.prerequisite_chain,
            self.requires,
            self.enables,
            self.edges,
            self.motivates_bridges,
        ) == (
            other.snapshot_seq,
            other.node_id,
            other.include_non_deductive,
            other.prerequisite_chain,
            other.requires,
            other.enables,
            other.edges,
            other.motivates_bridges,
        )


@dataclass(frozen=True)
class HybridSearchRequest:
    query: str
    snapshot_revision: int | None = None
    subject_filter: str | None = None
    bucket_filter: str | None = None
    limit: int = 20

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.query,
            self.snapshot_revision,
            self.subject_filter,
            self.bucket_filter,
            self.limit,
        ) == (
            other.query,
            other.snapshot_revision,
            other.subject_filter,
            other.bucket_filter,
            other.limit,
        )


@dataclass(frozen=True)
class HybridSearchResult:
    snapshot_seq: int
    query: str
    subject_filter: str | None
    bucket_filter: str | None
    hits: tuple[dict[str, object], ...]
    snapshot_version: str = "v2_seq_1"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.snapshot_seq,
            self.query,
            self.subject_filter,
            self.bucket_filter,
            self.hits,
            self.snapshot_version,
        ) == (
            other.snapshot_seq,
            other.query,
            other.subject_filter,
            other.bucket_filter,
            other.hits,
            other.snapshot_version,
        )


@dataclass(frozen=True)
class ContextPacketRequest:
    question: str
    token_budget: int = 3000
    snapshot_revision: int | None = None
    subject_filter: str | None = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.question,
            self.token_budget,
            self.snapshot_revision,
            self.subject_filter,
        ) == (
            other.question,
            other.token_budget,
            other.snapshot_revision,
            other.subject_filter,
        )


@dataclass(frozen=True)
class ContextPacketResult:
    snapshot_seq: int
    question: str
    token_budget: int
    estimated_tokens_used: int
    token_estimate_method: str
    budget_status: str
    included_nodes: tuple[dict[str, object], ...]
    included_edges: tuple[dict[str, object], ...]
    included_terms_docs: tuple[dict[str, object], ...]
    omitted_count: int
    omitted_by_budget: tuple[dict[str, object], ...]
    snapshot_revision: str = ""
    included_term_definitions: dict[str, list[dict[str, object]]] = field(default_factory=dict)
    omission_manifest_handle: str | None = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.snapshot_seq,
            self.question,
            self.token_budget,
            self.estimated_tokens_used,
            self.token_estimate_method,
            self.budget_status,
            self.included_nodes,
            self.included_edges,
            self.included_terms_docs,
            self.omitted_count,
            self.omitted_by_budget,
            self.snapshot_revision,
            self.included_term_definitions,
            self.omission_manifest_handle,
        ) == (
            other.snapshot_seq,
            other.question,
            other.token_budget,
            other.estimated_tokens_used,
            other.token_estimate_method,
            other.budget_status,
            other.included_nodes,
            other.included_edges,
            other.included_terms_docs,
            other.omitted_count,
            other.omitted_by_budget,
            other.snapshot_revision,
            other.included_term_definitions,
            other.omission_manifest_handle,
        )


@dataclass(frozen=True)
class GapsReport:
    snapshot_seq: int
    owed_nodes: tuple[dict[str, object], ...]
    legacy_unattested_nodes: tuple[dict[str, object], ...]
    unapproved_edges: tuple[dict[str, object], ...]
    broken_locators: tuple[dict[str, object], ...]
    stale_statement_reviews: tuple[dict[str, object], ...]
    counts: dict[str, int]
    snapshot_version: str = "v2_seq_1"
    gaps: tuple[dict[str, object], ...] = ()

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.snapshot_seq,
            self.owed_nodes,
            self.legacy_unattested_nodes,
            self.unapproved_edges,
            self.broken_locators,
            self.stale_statement_reviews,
            self.counts,
            self.snapshot_version,
            self.gaps,
        ) == (
            other.snapshot_seq,
            other.owed_nodes,
            other.legacy_unattested_nodes,
            other.unapproved_edges,
            other.broken_locators,
            other.stale_statement_reviews,
            other.counts,
            other.snapshot_version,
            other.gaps,
        )


@dataclass(frozen=True)
class ProposalNodeInput:
    node: dict[str, object]
    snapshot_revision: int
    actor_ref: str | None = None
    lease_token: str | None = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.node,
            self.snapshot_revision,
            self.actor_ref,
            self.lease_token,
        ) == (
            other.node,
            other.snapshot_revision,
            other.actor_ref,
            other.lease_token,
        )


@dataclass(frozen=True)
class ProposalEdgeInput:
    edge: dict[str, object]
    terms_docs: tuple[dict[str, object], ...]
    snapshot_revision: int
    actor_ref: str | None = None
    lease_token: str | None = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.edge,
            self.terms_docs,
            self.snapshot_revision,
            self.actor_ref,
            self.lease_token,
        ) == (
            other.edge,
            other.terms_docs,
            other.snapshot_revision,
            other.actor_ref,
            other.lease_token,
        )


@dataclass(frozen=True)
class ProposalRecord:
    proposal_id: str
    snapshot_revision: int
    target_kind: str
    actor_ref: str | None
    gate_status: str
    payload: dict[str, object]
    gate_receipt_sha256: str | None = None
    gate_receipt: dict[str, object] | None = None
    authority_effect: str = "None"
    bucket: str | None = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.proposal_id,
            self.snapshot_revision,
            self.target_kind,
            self.actor_ref,
            self.gate_status,
            self.payload,
            self.gate_receipt_sha256,
            self.gate_receipt,
            self.authority_effect,
            self.bucket,
        ) == (
            other.proposal_id,
            other.snapshot_revision,
            other.target_kind,
            other.actor_ref,
            other.gate_status,
            other.payload,
            other.gate_receipt_sha256,
            other.gate_receipt,
            other.authority_effect,
            other.bucket,
        )


@dataclass(frozen=True)
class LeaseClaimRequest:
    claim_id: str
    snapshot_revision: int
    holder_id: str
    queue_kind: str = "curation"
    ttl_seconds: int = 300

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.claim_id,
            self.snapshot_revision,
            self.holder_id,
            self.queue_kind,
            self.ttl_seconds,
        ) == (
            other.claim_id,
            other.snapshot_revision,
            other.holder_id,
            other.queue_kind,
            other.ttl_seconds,
        )


@dataclass(frozen=True)
class LeaseClaimResult:
    acquired: bool
    claim_id: str
    snapshot_revision: int
    holder_id: str
    lease_token: str
    queue_kind: str
    expires_at_utc: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.acquired,
            self.claim_id,
            self.snapshot_revision,
            self.holder_id,
            self.lease_token,
            self.queue_kind,
            self.expires_at_utc,
        ) == (
            other.acquired,
            other.claim_id,
            other.snapshot_revision,
            other.holder_id,
            other.lease_token,
            other.queue_kind,
            other.expires_at_utc,
        )


@dataclass(frozen=True)
class PaperCompileRequest:
    dag_ids: tuple[str, ...]
    out_dir: str
    allow_conditional: bool = False
    include_imagined: bool = True
    paper_id: str | None = None
    title: str | None = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.dag_ids,
            self.out_dir,
            self.allow_conditional,
            self.include_imagined,
            self.paper_id,
            self.title,
        ) == (
            other.dag_ids,
            other.out_dir,
            other.allow_conditional,
            other.include_imagined,
            other.paper_id,
            other.title,
        )


@dataclass(frozen=True)
class IngestSourceRequest:
    attach_to: str | None = None
    scheme: str | None = None
    identifier: str | None = None
    uri: str | None = None
    media_type: str | None = None
    filename: str | None = None
    content: str | None = None
    content_sha256: str | None = None
    source_path: str | None = None
    snapshot_revision: int | str | None = None
    authority_effect: str = "None"
    requested_bucket: str | None = None
    requested_gate_status: str | None = None
    allow_unplaced: bool = False
    rights_policy: dict[str, object] | None = None
    external_work: dict[str, object] | None = None
    external_edition: dict[str, object] | None = None
    external_result: dict[str, object] | None = None
    local_contribution_role: str = "cites"
    local_contributors: tuple[str, ...] = ()

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.attach_to,
            self.scheme,
            self.identifier,
            self.uri,
            self.media_type,
            self.filename,
            self.content,
            self.content_sha256,
            self.source_path,
            self.snapshot_revision,
            self.authority_effect,
            self.requested_bucket,
            self.requested_gate_status,
            self.allow_unplaced,
            self.rights_policy,
            self.external_work,
            self.external_edition,
            self.external_result,
            self.local_contribution_role,
            self.local_contributors,
        ) == (
            other.attach_to,
            other.scheme,
            other.identifier,
            other.uri,
            other.media_type,
            other.filename,
            other.content,
            other.content_sha256,
            other.source_path,
            other.snapshot_revision,
            other.authority_effect,
            other.requested_bucket,
            other.requested_gate_status,
            other.allow_unplaced,
            other.rights_policy,
            other.external_work,
            other.external_edition,
            other.external_result,
            other.local_contribution_role,
            other.local_contributors,
        )
