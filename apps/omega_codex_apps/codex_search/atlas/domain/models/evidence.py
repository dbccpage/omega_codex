"""Domain value objects and enums for evidence states, queues, and witnesses."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any

from .identifiers import LineSpan


class EffectiveStatus(str, Enum):
    DISCHARGED = "DISCHARGED"
    DERIVED_CONDITIONALLY = "DERIVED_CONDITIONALLY"
    ESTABLISHED = "ESTABLISHED"
    SUPPLIED_TERMS = "SUPPLIED_TERMS"
    PRICED_OPEN = "PRICED_OPEN"
    QUARANTINED_UNVERIFIED = "QUARANTINED_UNVERIFIED"
    OPEN = "OPEN"
    HISTORICAL_STAGE_RECORD = "HISTORICAL_STAGE_RECORD"
    UNREGISTERED = "UNREGISTERED"


class WorkQueueKind(str, Enum):
    Q1 = "Q1"
    Q2 = "Q2"
    Q3 = "Q3"
    Q4 = "Q4"


class VerificationType(str, Enum):
    REPORTED_BY_SOURCE = "reported_by_source"
    FORMALLY_CHECKED = "formally_checked"
    RUST_CHECK_REGISTERED = "rust_check_registered"
    EXECUTION_RECORDED = "execution_recorded"
    NUMERICALLY_TESTED = "numerically_tested"
    INDEPENDENTLY_REPLAYED = "independently_replayed"
    HUMAN_REVIEWED = "human_reviewed"


@dataclass(frozen=True)
class HumanReviewRecord:
    """Explicit human review attestation (never inferred from automated audits)."""

    reviewer: str
    reviewed_version: str
    scope: str
    review_record: str

    @classmethod
    def from_raw(cls, raw: Any) -> "HumanReviewRecord | None":
        if not isinstance(raw, dict):
            return None
        reviewer = raw.get("reviewer")
        reviewed_version = raw.get("reviewed_version")
        scope = raw.get("scope")
        review_record = raw.get("review_record")
        if reviewer and reviewed_version and scope and review_record:
            return cls(
                reviewer=str(reviewer),
                reviewed_version=str(reviewed_version),
                scope=str(scope),
                review_record=str(review_record),
            )
        return None

    def to_dict(self) -> dict[str, str]:
        return {
            "reviewer": self.reviewer,
            "reviewed_version": self.reviewed_version,
            "scope": self.scope,
            "review_record": self.review_record,
        }


@dataclass(frozen=True)
class EvidenceState:
    """Snapshot-bound verification state of a DAG claim node."""

    prose_referenced: bool
    existing_doc_refs: tuple[str, ...]
    lean_source_present: bool
    lean_file: str | None
    lean_receipt_present: bool
    lean_receipt: str | None
    lean_receipt_verified: bool
    registered_rust_paths: tuple[str, ...]
    existing_rust_checks: tuple[str, ...]
    missing_registered_rust_paths: tuple[str, ...]
    rust_check_registered: bool
    gated_receipts: tuple[str, ...]
    gated_execution_summary: str
    rust_execution_recorded: bool
    rust_current_receipt: bool
    rust_independently_replayed: bool
    automated_tripartite_classification: str
    human_reviewed: bool
    human_review_record: HumanReviewRecord | None
    verification_types: tuple[str, ...]
    receipt_binding_scope: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "prose_referenced": self.prose_referenced,
            "existing_doc_refs": list(self.existing_doc_refs),
            "lean_source_present": self.lean_source_present,
            "lean_file": self.lean_file,
            "lean_receipt_present": self.lean_receipt_present,
            "lean_receipt": self.lean_receipt,
            "lean_receipt_verified": self.lean_receipt_verified,
            "registered_rust_paths": list(self.registered_rust_paths),
            "existing_rust_checks": list(self.existing_rust_checks),
            "missing_registered_rust_paths": list(self.missing_registered_rust_paths),
            "rust_check_registered": self.rust_check_registered,
            "gated_receipts": list(self.gated_receipts),
            "gated_execution_summary": self.gated_execution_summary,
            "rust_execution_recorded": self.rust_execution_recorded,
            "rust_current_receipt": self.rust_current_receipt,
            "rust_independently_replayed": self.rust_independently_replayed,
            "automated_tripartite_classification": self.automated_tripartite_classification,
            "human_reviewed": self.human_reviewed,
            "human_review_record": self.human_review_record.to_dict() if self.human_review_record else None,
            "verification_types": list(self.verification_types),
            "receipt_binding_scope": self.receipt_binding_scope,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "EvidenceState":
        hr = HumanReviewRecord.from_raw(data.get("human_review_record"))
        return cls(
            prose_referenced=bool(data.get("prose_referenced", False)),
            existing_doc_refs=tuple(data.get("existing_doc_refs") or ()),
            lean_source_present=bool(data.get("lean_source_present", False)),
            lean_file=data.get("lean_file"),
            lean_receipt_present=bool(data.get("lean_receipt_present", False)),
            lean_receipt=data.get("lean_receipt"),
            lean_receipt_verified=bool(data.get("lean_receipt_verified", False)),
            registered_rust_paths=tuple(data.get("registered_rust_paths") or ()),
            existing_rust_checks=tuple(data.get("existing_rust_checks") or ()),
            missing_registered_rust_paths=tuple(data.get("missing_registered_rust_paths") or ()),
            rust_check_registered=bool(data.get("rust_check_registered", False)),
            gated_receipts=tuple(data.get("gated_receipts") or ()),
            gated_execution_summary=str(data.get("gated_execution_summary", "NONE")),
            rust_execution_recorded=bool(data.get("rust_execution_recorded", False)),
            rust_current_receipt=bool(data.get("rust_current_receipt", False)),
            rust_independently_replayed=bool(data.get("rust_independently_replayed", False)),
            automated_tripartite_classification=str(data.get("automated_tripartite_classification", "UNCLASSIFIED")),
            human_reviewed=bool(data.get("human_reviewed", False)),
            human_review_record=hr,
            verification_types=tuple(data.get("verification_types") or ()),
            receipt_binding_scope=str(data.get("receipt_binding_scope", "LEAN_OR_PROSE_ONLY")),
        )


@dataclass(frozen=True)
class WorkQueueAssignment:
    """Disjoint Q1..Q4 queue routing assignment for a ResultCard."""

    queue: WorkQueueKind
    reason: str

    def as_tuple(self) -> tuple[str, str]:
        return self.queue.value, self.reason


@dataclass(frozen=True)
class NegativeWitness:
    """Explicit countermodel or obstruction line recorded in source prose."""

    kind: str
    text: str
    source_path: str
    line_span: LineSpan
    source_blob_sha256: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "text": self.text,
            "source_path": self.source_path,
            "line_span": self.line_span.as_list(),
            "source_blob_sha256": self.source_blob_sha256,
        }


@dataclass(frozen=True)
class SourcePointer:
    """Ranked pointer into a committed source file for a claim."""

    kind: str
    source_path: str
    source_blob_sha256: str
    line_span: LineSpan

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "source_path": self.source_path,
            "source_blob_sha256": self.source_blob_sha256,
            "line_span": self.line_span.as_list(),
        }
