"""Domain entities and aggregate root for claims, inference steps, and result cards."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .evidence import EvidenceState, WorkQueueAssignment, WorkQueueKind


@dataclass(frozen=True)
class ClaimContract:
    """Applicability and verification contract for a single claim ID."""

    id: str
    bucket: str
    status_detail: str
    effective_status: str
    holds_on: tuple[str, ...]
    defines_terms: tuple[str, ...]
    discharged_by: tuple[str, ...]
    evidence_refs: tuple[str, ...]
    evidence_state: dict[str, Any]
    verification_types: tuple[str, ...]
    receipt_binding_scope: str
    code: str | None = None
    title: str | None = None

    def to_dict(self) -> dict[str, Any]:
        payload: dict[str, Any] = {"id": self.id}
        if self.code is not None:
            payload["code"] = self.code
        if self.title is not None:
            payload["title"] = self.title
        payload.update(
            {
                "bucket": self.bucket,
                "status_detail": self.status_detail,
                "effective_status": self.effective_status,
                "holds_on": list(self.holds_on),
                "defines_terms": list(self.defines_terms),
                "discharged_by": list(self.discharged_by),
                "evidence_refs": list(self.evidence_refs),
                "evidence_state": dict(self.evidence_state),
                "verification_types": list(self.verification_types),
                "receipt_binding_scope": self.receipt_binding_scope,
            }
        )
        return payload


@dataclass(frozen=True)
class StepPremise:
    premise_id: str
    premise_version: str
    edge_kind: str
    is_jointly_required: bool
    note: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "premise_id": self.premise_id,
            "premise_version": self.premise_version,
            "edge_kind": self.edge_kind,
            "is_jointly_required": self.is_jointly_required,
            "note": self.note,
        }


@dataclass(frozen=True)
class InferenceStep:
    step_id: str
    conclusion_id: str
    conclusion_version: str
    method: str
    grouping_origin: str
    applicable_terms: tuple[str, ...]
    jointly_required_premises: tuple[StepPremise, ...]
    verification_type: str
    evidence_receipt: str | None

    def to_dict(self) -> dict[str, Any]:
        return {
            "step_id": self.step_id,
            "conclusion_id": self.conclusion_id,
            "conclusion_version": self.conclusion_version,
            "method": self.method,
            "grouping_origin": self.grouping_origin,
            "applicable_terms": list(self.applicable_terms),
            "jointly_required_premises": [p.to_dict() for p in self.jointly_required_premises],
            "verification_type": self.verification_type,
            "evidence_receipt": self.evidence_receipt,
        }


@dataclass(frozen=True)
class MotivationLink:
    from_id: str
    from_version: str
    to_id: str
    to_version: str
    kind: str
    note: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "from_id": self.from_id,
            "from_version": self.from_version,
            "to_id": self.to_id,
            "to_version": self.to_version,
            "kind": self.kind,
            "note": self.note,
        }


@dataclass(frozen=True)
class SubjectEntry:
    """Controlled subject classification entry (MSC2020, PhySH, or PhilPapers)."""

    key: str
    system: str
    code: str
    label: str
    role: str = "primary"

    @property
    def display(self) -> str:
        return f"{self.system} {self.code}".strip()

    def to_dict(self) -> dict[str, str]:
        return {
            "key": self.key,
            "system": self.system,
            "code": self.code,
            "label": self.label,
            "role": self.role,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "SubjectEntry":
        return cls(
            key=str(data.get("key", "")),
            system=str(data.get("system", "")),
            code=str(data.get("code", "")),
            label=str(data.get("label", "")),
            role=str(data.get("role", "primary")),
        )


@dataclass(frozen=True)
class SubjectClassification:
    """Reviewed subject taxonomy record bound to a canonical DAG claim."""

    topic_review: str
    claim_role: str
    role_basis: str
    descriptive_slug: str
    primary_subject: SubjectEntry | None
    secondary_subjects: tuple[SubjectEntry, ...] = ()
    source_stage_context: str = ""
    matching_subject_source: str = ""
    reviewed_against: str = ""
    review_comparison: str = ""
    rationale: str = ""

    def all_subjects(self) -> tuple[SubjectEntry, ...]:
        head = (self.primary_subject,) if self.primary_subject is not None else ()
        return head + self.secondary_subjects

    def to_dict(self) -> dict[str, Any]:
        return {
            "topic_review": self.topic_review,
            "claim_role": self.claim_role,
            "role_basis": self.role_basis,
            "descriptive_slug": self.descriptive_slug,
            "primary_subject": self.primary_subject.to_dict() if self.primary_subject is not None else None,
            "secondary_subjects": [s.to_dict() for s in self.secondary_subjects],
            "source_stage_context": self.source_stage_context,
            "matching_subject_source": self.matching_subject_source,
            "reviewed_against": self.reviewed_against,
            "review_comparison": self.review_comparison,
            "rationale": self.rationale,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "SubjectClassification":
        prim_raw = data.get("primary_subject")
        prim = SubjectEntry.from_dict(prim_raw) if isinstance(prim_raw, dict) else None
        sec_raw = data.get("secondary_subjects") or ()
        secs = tuple(SubjectEntry.from_dict(s) for s in sec_raw if isinstance(s, dict))
        return cls(
            topic_review=str(data.get("topic_review", "")),
            claim_role=str(data.get("claim_role", "")),
            role_basis=str(data.get("role_basis", "")),
            descriptive_slug=str(data.get("descriptive_slug", "")),
            primary_subject=prim,
            secondary_subjects=secs,
            source_stage_context=str(data.get("source_stage_context", "")),
            matching_subject_source=str(data.get("matching_subject_source", "")),
            reviewed_against=str(data.get("reviewed_against", "")),
            review_comparison=str(data.get("review_comparison", "")),
            rationale=str(data.get("rationale", "")),
        )

    def compact_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "topic_review": self.topic_review,
            "claim_role": self.claim_role,
        }
        if self.descriptive_slug:
            out["descriptive_slug"] = self.descriptive_slug
        if self.primary_subject is not None:
            out["primary"] = (
                f"{self.primary_subject.system} {self.primary_subject.code}: "
                f"{self.primary_subject.label} ({self.primary_subject.key})"
            )
        if self.secondary_subjects:
            out["secondary"] = [
                f"{s.system} {s.code}: {s.label} ({s.key})" for s in self.secondary_subjects
            ]
        if self.rationale:
            out["rationale"] = self.rationale
        return out

    def fts_text(self) -> str:
        parts: list[str] = []
        if self.descriptive_slug:
            parts.append(self.descriptive_slug)
            parts.append(self.descriptive_slug.replace("-", " "))
        if self.claim_role:
            parts.append(self.claim_role.replace("-", " "))
        for subj in self.all_subjects():
            for piece in (subj.key, subj.key.replace("-", " "), subj.system, subj.code, subj.label):
                if piece and piece not in parts:
                    parts.append(piece)
        return " ".join(parts)

    def matches_subject(self, subject_filter: str) -> bool:
        needle = subject_filter.strip().lower()
        if not needle:
            return True
        if self.descriptive_slug and self.descriptive_slug.lower() == needle:
            return True
        for subj in self.all_subjects():
            sys_low = subj.system.lower()
            code_low = subj.code.lower()
            sys_colon_code = f"{sys_low}:{code_low}"
            if (
                subj.key.lower() == needle
                or sys_low == needle
                or code_low == needle
                or subj.display.lower() == needle
                or sys_colon_code == needle
                or needle in subj.label.lower()
                or (
                    subj.system == "MSC2020"
                    and len(needle) >= 2
                    and needle[0].isdigit()
                    and code_low.startswith(needle)
                )
                or (
                    subj.system == "ACM_CCS"
                    and len(needle) >= 4
                    and needle.isdigit()
                    and code_low.startswith(needle)
                )
                or (
                    subj.system == "MeSH"
                    and len(needle) >= 3
                    and code_low.startswith(needle)
                )
            ):
                return True
        return False


@dataclass(frozen=True)
class ResultCard:
    """Layer-2 Result Card aggregate root holding contract, evidence, steps, and pointers."""

    payload: dict[str, Any]

    @property
    def result_id(self) -> str:
        return str(self.payload["result_id"])

    @property
    def bucket(self) -> str:
        return str(self.payload.get("bucket", ""))

    @property
    def effective_status(self) -> str:
        return str(self.payload.get("effective_status", ""))

    @property
    def holds_on(self) -> tuple[str, ...]:
        return tuple(self.payload.get("holds_on") or ())

    @property
    def outgoing_edge_ids(self) -> tuple[str, ...]:
        return tuple(self.payload.get("outgoing_edge_ids") or ())

    @property
    def incoming_edge_ids(self) -> tuple[str, ...]:
        return tuple(self.payload.get("incoming_edge_ids") or ())

    @property
    def artifacts(self) -> tuple[dict[str, Any], ...]:
        raw = self.payload.get("artifacts")
        return tuple(raw) if isinstance(raw, list) else ()

    @property
    def gate_status(self) -> str:
        return str(self.payload.get("gate_status", "LEGACY_UNATTESTED"))

    @property
    def statement_sha256(self) -> str | None:
        val = self.payload.get("statement_sha256")
        return str(val) if isinstance(val, str) and val else None

    @property
    def revision(self) -> int:
        val = self.payload.get("revision", 1)
        return int(val) if isinstance(val, int) else 1

    @property
    def evidence_state(self) -> EvidenceState | None:
        raw = self.payload.get("evidence_state")
        if not isinstance(raw, dict):
            return None
        return EvidenceState.from_dict(raw)

    @property
    def subject_taxonomy(self) -> SubjectClassification | None:
        raw = self.payload.get("subject_taxonomy")
        if not isinstance(raw, dict):
            return None
        return SubjectClassification.from_dict(raw)

    def matches_subject(self, subject_filter: str | None) -> bool:
        if not subject_filter or not subject_filter.strip():
            return True
        tax = self.subject_taxonomy
        return tax.matches_subject(subject_filter) if tax is not None else False

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "ResultCard":
        return cls(payload=dict(data))

    def to_dict(self) -> dict[str, Any]:
        return dict(self.payload)

    def classify_work_queue(self) -> WorkQueueAssignment | None:
        """Route this card into disjoint work queues Q4 -> Q1 -> Q2 -> Q3."""
        if self.effective_status in {"OPEN", "PRICED_OPEN"}:
            return WorkQueueAssignment(WorkQueueKind.Q4, self.effective_status)
        state = self.payload.get("evidence_state")
        if not isinstance(state, dict):
            return None
        if state.get("missing_registered_rust_paths"):
            return WorkQueueAssignment(WorkQueueKind.Q1, "missing_registered_rust_paths")
        if state.get("lean_source_present") and state.get("lean_receipt_present") is False:
            return WorkQueueAssignment(WorkQueueKind.Q1, "lean_source_without_receipt")
        if state.get("gated_execution_summary") == "RECORDED_UNDER_PYTHON":
            return WorkQueueAssignment(WorkQueueKind.Q2, "RECORDED_UNDER_PYTHON")
        if self.bucket == "DERIVED" and not (
            state.get("lean_receipt_verified") and state.get("rust_current_receipt")
        ):
            return WorkQueueAssignment(WorkQueueKind.Q3, "derived_evidence_gap")
        return None

    def missing_evidence_warnings(self) -> list[str]:
        """Generate honest missing-evidence warnings strictly from evidence_state."""
        c = self.payload
        rid = c["result_id"]
        code = c.get("code", "")
        ev = c.get("evidence_state") or {}
        lean_verified = bool(ev.get("lean_receipt_verified"))
        rust_registered = bool(ev.get("rust_check_registered"))
        rust_current = bool(ev.get("rust_current_receipt"))
        missing_rust = ev.get("missing_registered_rust_paths") or []

        warnings: list[str] = []
        eff = c.get("effective_status")
        if eff == "OPEN":
            warnings.append(
                f"{rid} ({code}): remains OPEN_PROOF_OBLIGATION on terms {c['holds_on']}; no formal proof or discharging node exists."
            )
        elif eff == "PRICED_OPEN":
            warnings.append(
                f"{rid} ({code}): remains PRICED_PROOF_OBLIGATION pricing terms {c['defines_terms'] or c['holds_on']}."
            )
        elif eff == "QUARANTINED_UNVERIFIED":
            warnings.append(
                f"{rid} ({code}): QUARANTINED ({c['status_detail']}); not replayed in active Lean/Rust kernel."
            )
        elif c.get("bucket") == "DERIVED":
            if not lean_verified and not rust_current:
                warnings.append(
                    f"{rid} ({code}): marked DERIVED ({c['status_detail']}) but has neither a verified Lean 4 receipt nor a current Rust execution receipt."
                )
            elif lean_verified and not rust_registered:
                warnings.append(
                    f"{rid} ({code}): Lean 4 proof verified ({c.get('lean_module')}), but no native Rust check is registered."
                )
            elif lean_verified and rust_registered and not rust_current:
                warnings.append(
                    f"{rid} ({code}): Lean 4 proof verified ({c.get('lean_module')}); Rust check registered but lacks a current execution receipt."
                )
            elif rust_current and not lean_verified:
                warnings.append(
                    f"{rid} ({code}): current Rust execution receipt verified, but no verified Lean 4 proof receipt is present."
                )

        if missing_rust:
            warnings.append(
                f"{rid} ({code}): registered rust_checks path(s) missing from Git snapshot: {missing_rust}."
            )
        return warnings
