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
    def evidence_state(self) -> EvidenceState | None:
        raw = self.payload.get("evidence_state")
        if not isinstance(raw, dict):
            return None
        return EvidenceState.from_dict(raw)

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
