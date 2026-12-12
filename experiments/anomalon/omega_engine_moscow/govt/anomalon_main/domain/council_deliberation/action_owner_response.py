"""Signed responses to retained proposals, without execution authority. AuthorityEffect: None."""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import TYPE_CHECKING, ClassVar

from omega_engine_governance.domain.council_deliberation.action_proposal import (
    MAX_ACTION_PROPOSALS,
    ActionProposal,
    validate_action_proposals,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    canonical_bytes,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

if TYPE_CHECKING:
    from omega_engine_governance.domain.council_deliberation.deliberation_session import (
        DeliberationSession,
    )

SCHEMA = "oegov-action-owner-response-v1"
_FIELDS = {"schema", "session_id", "context_digest", "action_id", "proposal_command_digest",
           "principal_id", "grant_id", "expected_storage_revision", "request_id", "response", "signature"}


def _require_digest(value: Digest) -> None:
    if type(value) is not Digest or type(value.value) is not str or re.fullmatch(r"[0-9a-f]{64}", value.value) is None:
        raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE")
    Digest.sha256(value)


def _wire_digest(value: str) -> Digest:
    if type(value) is not str or re.fullmatch(r"[0-9a-f]{64}", value) is None:
        raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE")
    return Digest.sha256(value)


def _require_revision(value: int) -> None:
    if type(value) is not int or not 1 <= value <= (1 << 63) - 1:
        raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE")


@dataclass(frozen=True, slots=True)
class SignedActionOwnerResponse:
    session_id: str
    context_digest: Digest
    action_id: str
    proposal_command_digest: Digest
    principal_id: str
    grant_id: str
    expected_storage_revision: int
    request_id: str
    response: str
    signature: str
    schema: ClassVar[str] = SCHEMA

    def __post_init__(self) -> None:
        try:
            for value in (self.session_id, self.action_id, self.principal_id, self.grant_id, self.request_id):
                require_identifier(value)
            _require_digest(self.context_digest)
            _require_digest(self.proposal_command_digest)
            _require_revision(self.expected_storage_revision)
            if type(self.response) is not str or self.response not in ("ACCEPT", "DECLINE"):
                raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE")
            _wire_digest(self.signature)
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE") from exc

    def signing_payload(self) -> dict:
        return {"schema": SCHEMA, "session_id": self.session_id, "context_digest": self.context_digest.value,
                "action_id": self.action_id, "proposal_command_digest": self.proposal_command_digest.value,
                "principal_id": self.principal_id, "grant_id": self.grant_id,
                "expected_storage_revision": self.expected_storage_revision,
                "request_id": self.request_id, "response": self.response}

    def to_payload(self) -> dict:
        return {**self.signing_payload(), "signature": self.signature}

    @classmethod
    def from_payload(cls, payload: dict) -> SignedActionOwnerResponse:
        if type(payload) is not dict or set(payload) != _FIELDS or payload["schema"] != SCHEMA:
            raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE")
        fields = {key: value for key, value in payload.items() if key != "schema"}
        fields["context_digest"] = _wire_digest(fields["context_digest"])
        fields["proposal_command_digest"] = _wire_digest(fields["proposal_command_digest"])
        return cls(**fields)

    @property
    def digest(self) -> Digest:
        self.__post_init__()
        return content_digest(canonical_bytes(self.to_payload()))


@dataclass(frozen=True, slots=True)
class ActionOwnerResponse:
    sequence: int
    response: SignedActionOwnerResponse
    response_digest: Digest

    def __post_init__(self) -> None:
        if type(self.sequence) is not int or not 1 <= self.sequence <= MAX_ACTION_PROPOSALS:
            raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_HISTORY")
        if type(self.response) is not SignedActionOwnerResponse:
            raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_HISTORY")
        _require_digest(self.response_digest)
        if self.response_digest != self.response.digest:
            raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_HISTORY")

    def to_payload(self) -> dict:
        return {"sequence": self.sequence, "response": self.response.to_payload(),
                "response_digest": self.response_digest.value}


def _proposal_for(session: DeliberationSession, response: SignedActionOwnerResponse) -> ActionProposal:
    if response.session_id != session.id.value:
        raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
    if session.decision is None or response.context_digest != session.decision.context.digest:
        raise DomainInvariantError("ACTION_OWNER_RESPONSE_CONTEXT_MISMATCH")
    proposal = next((p for p in session.action_proposals if p.command.action_id == response.action_id), None)
    if proposal is None:
        raise DomainInvariantError("ACTION_OWNER_RESPONSE_PROPOSAL_REQUIRED")
    if proposal.command_digest != response.proposal_command_digest:
        raise DomainInvariantError("ACTION_OWNER_RESPONSE_PROPOSAL_MISMATCH")
    return proposal


def _validate_record(session: DeliberationSession, record: ActionOwnerResponse, sequence: int,
                     previous_revision: int, target_revision: int) -> None:
    if type(record) is not ActionOwnerResponse:
        raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_HISTORY")
    record.__post_init__()
    proposal = _proposal_for(session, record.response)
    revision = record.response.expected_storage_revision
    if (record.sequence != sequence or not previous_revision < revision < target_revision
            or revision <= proposal.expected_storage_revision):
        raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_HISTORY")


def validate_action_owner_responses(session: DeliberationSession, *, target_revision: int | None = None) -> None:
    """Validate retained bindings, without claiming current grants or rechecking HMAC keys."""
    try:
        validate_action_proposals(session, target_revision=target_revision)
        records = session.action_owner_responses
        if type(records) is not tuple or len(records) > MAX_ACTION_PROPOSALS:
            raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_HISTORY")
        if not records:
            return
        target = session.storage_revision if target_revision is None else target_revision
        _require_revision(target)
        request_ids, action_ids = set(), set()
        previous_revision = 0
        for sequence, record in enumerate(records, 1):
            _validate_record(session, record, sequence, previous_revision, target)
            response = record.response
            if response.request_id in request_ids or response.action_id in action_ids:
                raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_HISTORY")
            request_ids.add(response.request_id)
            action_ids.add(response.action_id)
            previous_revision = response.expected_storage_revision
    except (ValueError, TypeError, AttributeError, DomainInvariantError) as exc:
        raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_HISTORY") from exc


def check_action_owner_response(session: DeliberationSession, response: SignedActionOwnerResponse) -> bool:
    """Check replay and structural admission; the caller must authenticate fresh responses."""
    validate_action_owner_responses(session)
    if type(response) is not SignedActionOwnerResponse:
        raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE")
    digest = response.digest
    existing = next((r for r in session.action_owner_responses if r.response.request_id == response.request_id), None)
    if existing is not None:
        if existing.response_digest != digest:
            raise DomainInvariantError("ACTION_OWNER_RESPONSE_REQUEST_CONFLICT")
        return False
    _proposal_for(session, response)
    if response.expected_storage_revision != session.storage_revision:
        raise DomainInvariantError("SESSION_REVISION_CONFLICT")
    if any(r.response.action_id == response.action_id for r in session.action_owner_responses):
        raise DomainInvariantError("ACTION_OWNER_RESPONSE_ALREADY_RECORDED")
    if len(session.action_owner_responses) == MAX_ACTION_PROPOSALS:
        raise DomainInvariantError("ACTION_OWNER_RESPONSE_LIMIT")
    session.next_storage_revision()
    return True


def record_action_owner_response(session: DeliberationSession, response: SignedActionOwnerResponse) -> bool:
    if not check_action_owner_response(session, response):
        return False
    session.action_owner_responses += (ActionOwnerResponse(
        len(session.action_owner_responses) + 1, response, response.digest,
    ),)
    return True
