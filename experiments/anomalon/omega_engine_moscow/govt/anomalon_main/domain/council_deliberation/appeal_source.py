"""Bounded retained decision and dissent custody for a new appeal. AuthorityEffect: None."""

from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass
from typing import TYPE_CHECKING

from omega_engine_governance.domain.council_deliberation.attendance_report import AttendanceReport
from omega_engine_governance.domain.council_deliberation.council_statement import (
    CouncilStatement,
    statement_history_payload,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    canonical_bytes,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.council_deliberation.finalization_request import (
    FinalizationRequest,
    RejectionFinalizationRequest,
)
from omega_engine_governance.domain.council_deliberation.fixture_observation import (
    FixtureObservationRecord,
    fixture_json_object,
)
from omega_engine_governance.domain.council_deliberation.observation_history import (
    observation_payload,
    observation_payload_state,
)
from omega_engine_governance.domain.council_deliberation.resolution_decree import ResolutionDecree
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier

if TYPE_CHECKING:
    from omega_engine_governance.domain.council_deliberation.council_appeal import CouncilAppealLink
    from omega_engine_governance.domain.council_deliberation.deliberation_session import (
        DeliberationSession,
    )

SCHEMA = "oegov-appeal-source-v1"
MAX_APPEAL_SOURCE_BYTES = 4 * 1024 * 1024
MAX_APPEAL_SOURCE_DEPTH = 8


def _finalization_payload(record: FinalizationRequest | RejectionFinalizationRequest) -> dict:
    payload = {"schema": "oegov-finalization-request-v1", "request_id": record.request_id,
               "command_digest": record.command_digest.value}
    if type(record) is RejectionFinalizationRequest:
        payload.update(schema="oegov-finalization-request-v2", kind="CLOSE_REJECTED",
                       decision_receipt_digest=record.decision_receipt_digest.value)
    return payload


def _require_header(source: AppealSourceSnapshot) -> None:
    require_identifier(source.session_id)
    if (type(source.storage_revision) is not int or not 1 <= source.storage_revision < (1 << 63)
            or type(source.topic) is not str or not source.topic.strip()
            or type(source.status) is not SessionStatus
            or source.status not in (SessionStatus.RESOLVED, SessionStatus.REJECTED)):
        raise DomainInvariantError("INVALID_APPEAL_SOURCE")
    source.topic.encode("utf-8")
    if (type(source.decision) is not CouncilDecision or type(source.motion_text) is not str
            or type(source.receipt_digest) is not Digest
            or source.receipt_digest != Digest.sha256(source.receipt_digest)):
        raise DomainInvariantError("INVALID_APPEAL_SOURCE")
    expected = FinalizationRequest if source.status is SessionStatus.RESOLVED else RejectionFinalizationRequest
    if type(source.finalization_request) is not expected:
        raise DomainInvariantError("INVALID_APPEAL_SOURCE")


def _require_ancestry(source: AppealSourceSnapshot) -> None:
    from omega_engine_governance.domain.council_deliberation.council_appeal import CouncilAppealLink

    seen: set[str] = set()
    for _ in range(MAX_APPEAL_SOURCE_DEPTH):
        if type(source) is not AppealSourceSnapshot or source.session_id in seen:
            raise DomainInvariantError("INVALID_APPEAL_SOURCE")
        seen.add(source.session_id)
        if source.prior_appeal is None:
            return
        if type(source.prior_appeal) is not CouncilAppealLink:
            raise DomainInvariantError("INVALID_APPEAL_SOURCE")
        source = source.prior_appeal.source
    raise DomainInvariantError("APPEAL_SOURCE_LIMIT")


def _source_session(source: AppealSourceSnapshot, observations: dict) -> DeliberationSession:
    from omega_engine_governance.domain.council_deliberation.deliberation_session import (
        DeliberationSession,
    )

    decree = None
    if source.status is SessionStatus.RESOLVED:
        decree = ResolutionDecree(source.decision.context.council_id, source.motion_text, source.receipt_digest)
    return DeliberationSession(
        id=Identifier(source.session_id), storage_revision=source.storage_revision,
        council_name=source.decision.context.council_id, topic=source.topic, decision=source.decision,
        motion_text=source.motion_text, status=source.status, finalization_request=source.finalization_request,
        decree=decree, statements=source.statements, attendance_reports=source.attendance_reports,
        fixture_observations=source.fixture_observations, appeal_link=source.prior_appeal, **observations,
    )


def _validate_retained(source: AppealSourceSnapshot, observations: dict) -> None:
    source.decision.context.__post_init__()
    source.decision.__post_init__()
    for ballot in source.decision.ballots:
        ballot.__post_init__()
        if ballot.session_id != source.session_id:
            raise DomainInvariantError("INVALID_APPEAL_SOURCE")
    if source.receipt_digest != source.decision.receipt_digest(source.session_id):
        raise DomainInvariantError("INVALID_APPEAL_SOURCE")
    session = _source_session(source, observations)
    session.validate_motion()
    session.validate_finalization_request()
    session.validate_council_statements()
    session.validate_attendance()
    session.validate_fixture_observations()
    session.validate_appeal()


@dataclass(frozen=True, slots=True)
class AppealSourceSnapshot:
    session_id: str
    storage_revision: int
    topic: str
    decision: CouncilDecision
    motion_text: str
    status: SessionStatus
    finalization_request: FinalizationRequest | RejectionFinalizationRequest
    receipt_digest: Digest
    statements: tuple[CouncilStatement, ...]
    observations_json: str
    attendance_reports: tuple[AttendanceReport, ...]
    fixture_observations: tuple[FixtureObservationRecord, ...]
    prior_appeal: CouncilAppealLink | None = None

    def __post_init__(self) -> None:
        try:
            _require_header(self)
            _require_ancestry(self)
            payload = fixture_json_object(self.observations_json, MAX_APPEAL_SOURCE_BYTES)
            if (payload.get("schema") != "oegov-observations-v3"
                    or canonical_bytes(payload).decode() != self.observations_json):
                raise DomainInvariantError("INVALID_APPEAL_SOURCE")
            observations = observation_payload_state(payload, self.session_id, self.decision.context.digest.value)
            if len(canonical_bytes(self.to_payload())) > MAX_APPEAL_SOURCE_BYTES:
                raise DomainInvariantError("APPEAL_SOURCE_LIMIT")
            _validate_retained(self, observations)
        except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
            if isinstance(exc, DomainInvariantError) and exc.code == "APPEAL_SOURCE_LIMIT":
                raise
            raise DomainInvariantError("INVALID_APPEAL_SOURCE") from exc

    @classmethod
    def from_session(cls, source: DeliberationSession) -> AppealSourceSnapshot:
        try:
            source.validate_motion()
            source.validate_finalization_request()
            if source.decision is None or source.council_name != source.decision.context.council_id:
                raise DomainInvariantError("INVALID_APPEAL_SOURCE")
            snapshot = cls(source.id.value, source.storage_revision, source.topic, source.decision,
                source.motion_text, source.status, source.finalization_request,
                source.decision.receipt_digest(source.id.value), source.statements,
                canonical_bytes(observation_payload(source)).decode(), source.attendance_reports,
                source.fixture_observations, source.appeal_link)
            return deepcopy(snapshot)
        except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
            if isinstance(exc, DomainInvariantError) and exc.code == "APPEAL_SOURCE_LIMIT":
                raise
            raise DomainInvariantError("INVALID_APPEAL_SOURCE") from exc

    def to_payload(self) -> dict:
        context = self.decision.context
        return {
            "schema": SCHEMA, "session_id": self.session_id, "storage_revision": self.storage_revision,
            "topic": self.topic, "decision": {"schema": context.decision_schema, "authority_effect": "None",
                "context": context.to_payload(), "context_digest": context.digest.value,
                "ballots": [ballot.to_payload() for ballot in self.decision.ballots]},
            "motion_text": self.motion_text, "status": self.status.value,
            "finalization_request": _finalization_payload(self.finalization_request),
            "receipt_digest": self.receipt_digest.value, "statements": statement_history_payload(self.statements),
            "observations": fixture_json_object(self.observations_json, MAX_APPEAL_SOURCE_BYTES),
            "attendance": {"provenance": "OPERATOR_REPORTED", "identity_verification": "UNVERIFIED",
                           "entries": [report.to_payload() for report in self.attendance_reports]},
            "fixture_observations": [record.to_payload() for record in self.fixture_observations],
            "original_evidence": {"digest": context.evidence_digest.value,
                "content_status": "RETAINED_FIXTURE_INPUT_BYTES" if self.fixture_observations else "REFERENCE_ONLY"},
            "prior_appeal": self.prior_appeal.to_payload() if self.prior_appeal else None,
            "authority_effect": "None",
        }

    @property
    def digest(self) -> Digest:
        return content_digest(canonical_bytes(self.to_payload()))
