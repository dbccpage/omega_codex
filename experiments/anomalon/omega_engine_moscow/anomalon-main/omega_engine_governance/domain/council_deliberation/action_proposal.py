"""Proposed follow-up work, without owner acceptance or execution. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    canonical_bytes,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.council_deliberation.finalization_request import (
    FinalizationRequest,
)
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

if TYPE_CHECKING:
    from omega_engine_governance.domain.council_deliberation.deliberation_session import (
        DeliberationSession,
    )

MAX_ACTION_PROPOSALS = 64
MAX_STORAGE_REVISION = (1 << 63) - 1


def _require_digest(value: Digest) -> None:
    if type(value) is not Digest or value != Digest.sha256(value):
        raise DomainInvariantError("INVALID_ACTION_PROPOSAL")


def _require_revision(value: int) -> None:
    if type(value) is not int or not 1 <= value <= MAX_STORAGE_REVISION:
        raise DomainInvariantError("INVALID_ACTION_PROPOSAL")


def _require_text(value: str, limit: int) -> None:
    try:
        if type(value) is not str or not value.strip() or len(value.encode("utf-8")) > limit:
            raise DomainInvariantError("INVALID_ACTION_PROPOSAL")
    except UnicodeError as exc:
        raise DomainInvariantError("INVALID_ACTION_PROPOSAL") from exc


@dataclass(frozen=True, slots=True)
class ActionProposalCommand:
    action_id: str
    proposed_owner_label: str
    description: str
    due_condition: str
    execution_scope: str

    def __post_init__(self) -> None:
        require_identifier(self.action_id)
        _require_text(self.proposed_owner_label, 256)
        _require_text(self.description, 8192)
        _require_text(self.due_condition, 4096)
        _require_text(self.execution_scope, 8192)

    def to_payload(self) -> dict:
        return {"action_id": self.action_id, "proposed_owner_label": self.proposed_owner_label,
                "description": self.description, "due_condition": self.due_condition,
                "execution_scope": self.execution_scope}

    def digest(
        self, session_id: str, context_digest: Digest, source_receipt_digest: Digest,
        request_id: str, expected_storage_revision: int,
    ) -> Digest:
        self.__post_init__()
        require_identifier(session_id)
        require_identifier(request_id)
        _require_digest(context_digest)
        _require_digest(source_receipt_digest)
        _require_revision(expected_storage_revision)
        return content_digest(canonical_bytes({
            "schema": "oegov-action-proposal-command-v1", "session_id": session_id,
            "context_digest": context_digest.value, "source_receipt_digest": source_receipt_digest.value,
            "request_id": request_id, "expected_storage_revision": expected_storage_revision,
            **self.to_payload(),
        }))


@dataclass(frozen=True, slots=True)
class ActionProposal:
    sequence: int
    request_id: str
    expected_storage_revision: int
    source_receipt_digest: Digest
    command: ActionProposalCommand
    command_digest: Digest

    def __post_init__(self) -> None:
        if type(self.sequence) is not int or not 1 <= self.sequence <= MAX_ACTION_PROPOSALS:
            raise DomainInvariantError("INVALID_ACTION_PROPOSAL")
        require_identifier(self.request_id)
        _require_revision(self.expected_storage_revision)
        _require_digest(self.source_receipt_digest)
        _require_digest(self.command_digest)
        if type(self.command) is not ActionProposalCommand:
            raise DomainInvariantError("INVALID_ACTION_PROPOSAL")
        self.command.__post_init__()

    def to_payload(self) -> dict:
        return {"sequence": self.sequence, "request_id": self.request_id,
                "expected_storage_revision": self.expected_storage_revision,
                "source_receipt_digest": self.source_receipt_digest.value,
                **self.command.to_payload(), "command_digest": self.command_digest.value}


def action_proposal_source(session: DeliberationSession) -> CouncilDecision:
    """Validate retained proposal structure, without reauthenticating historical grants."""
    if (type(session.status) is not SessionStatus or session.status is not SessionStatus.RESOLVED
            or type(session.finalization_request) is not FinalizationRequest
            or type(session.decision) is not CouncilDecision or session.decree is None):
        raise DomainInvariantError("ACTION_PROPOSAL_SOURCE_REQUIRED")
    decision = CouncilDecision(session.decision.context, session.decision.ballots)
    if (session.council_name != decision.context.council_id
            or any(ballot.session_id != session.id.value for ballot in decision.ballots)):
        raise DomainInvariantError("ACTION_PROPOSAL_SOURCE_REQUIRED")
    session.validate_motion()
    session.validate_finalization_request()
    return decision


def _validate_record(
    record: ActionProposal, sequence: int, session: DeliberationSession, decision: CouncilDecision,
    previous_revision: int, target_revision: int,
) -> None:
    if type(record) is not ActionProposal:
        raise DomainInvariantError("INVALID_ACTION_PROPOSAL_HISTORY")
    record.__post_init__()
    if (record.sequence != sequence
            or not previous_revision < record.expected_storage_revision < target_revision
            or record.source_receipt_digest != decision.receipt_digest(session.id.value)
            or record.command_digest != record.command.digest(
                session.id.value, decision.context.digest, record.source_receipt_digest,
                record.request_id, record.expected_storage_revision,
            )):
        raise DomainInvariantError("INVALID_ACTION_PROPOSAL_HISTORY")


def validate_action_proposals(session: DeliberationSession, *, target_revision: int | None = None) -> None:
    try:
        records = session.action_proposals
        if type(records) is not tuple or len(records) > MAX_ACTION_PROPOSALS:
            raise DomainInvariantError("INVALID_ACTION_PROPOSAL_HISTORY")
        if not records:
            return
        decision = action_proposal_source(session)
        target = session.storage_revision if target_revision is None else target_revision
        _require_revision(target)
        request_ids, action_ids = set(), set()
        previous_revision = 0
        for sequence, record in enumerate(records, 1):
            _validate_record(record, sequence, session, decision, previous_revision, target)
            if record.request_id in request_ids or record.command.action_id in action_ids:
                raise DomainInvariantError("INVALID_ACTION_PROPOSAL_HISTORY")
            request_ids.add(record.request_id)
            action_ids.add(record.command.action_id)
            previous_revision = record.expected_storage_revision
    except DomainInvariantError as exc:
        raise DomainInvariantError("INVALID_ACTION_PROPOSAL_HISTORY") from exc


def record_action_proposal(
    session: DeliberationSession, command: ActionProposalCommand, *, request_id: str,
    expected_storage_revision: int, source_receipt_digest: Digest,
) -> bool:
    validate_action_proposals(session)
    decision = action_proposal_source(session)
    if type(command) is not ActionProposalCommand:
        raise DomainInvariantError("INVALID_ACTION_PROPOSAL")
    digest = command.digest(session.id.value, decision.context.digest, source_receipt_digest,
                            request_id, expected_storage_revision)
    existing = next((record for record in session.action_proposals if record.request_id == request_id), None)
    if existing is not None:
        if existing.command_digest != digest:
            raise DomainInvariantError("ACTION_PROPOSAL_REQUEST_CONFLICT")
        return False
    if source_receipt_digest != decision.receipt_digest(session.id.value):
        raise DomainInvariantError("ACTION_PROPOSAL_RECEIPT_MISMATCH")
    if expected_storage_revision != session.storage_revision:
        raise DomainInvariantError("SESSION_REVISION_CONFLICT")
    if any(record.command.action_id == command.action_id for record in session.action_proposals):
        raise DomainInvariantError("ACTION_PROPOSAL_ID_CONFLICT")
    if len(session.action_proposals) == MAX_ACTION_PROPOSALS:
        raise DomainInvariantError("ACTION_PROPOSAL_LIMIT")
    session.next_storage_revision()
    session.action_proposals += (ActionProposal(len(session.action_proposals) + 1, request_id,
        expected_storage_revision, source_receipt_digest, command, digest),)
    return True
