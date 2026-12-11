"""Strict owner-response custody and historical admission labels. AuthorityEffect: None."""

from __future__ import annotations

import json
import re
from copy import copy

from omega_engine_governance.domain.council_deliberation.action_owner_response import (
    ActionOwnerResponse,
    SignedActionOwnerResponse,
    validate_action_owner_responses,
)
from omega_engine_governance.domain.council_deliberation.action_proposal import MAX_ACTION_PROPOSALS
from omega_engine_governance.domain.council_deliberation.decision import canonical_bytes
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

SCHEMA = "oegov-action-owner-responses-v1"


def encode_action_owner_responses(session: DeliberationSession, *, target_revision: int) -> str:
    validate_action_owner_responses(session, target_revision=target_revision)
    return canonical_bytes({
        "schema": SCHEMA, "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value if session.decision else None,
        "entries": [record.to_payload() for record in session.action_owner_responses],
    }).decode()


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate owner response JSON key")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError("Nonfinite owner response JSON value")


def _decode_record(payload: dict) -> ActionOwnerResponse:
    if type(payload) is not dict or set(payload) != {"sequence", "response", "response_digest"}:
        raise ValueError("Invalid owner response record fields")
    digest = payload["response_digest"]
    if type(digest) is not str or re.fullmatch(r"[0-9a-f]{64}", digest) is None:
        raise ValueError("Invalid owner response record digest")
    return ActionOwnerResponse(payload["sequence"], SignedActionOwnerResponse.from_payload(payload["response"]),
                               Digest.sha256(digest))


def decode_action_owner_responses(raw: str | None, session: DeliberationSession) -> tuple[ActionOwnerResponse, ...]:
    if raw is None:
        return ()
    try:
        if type(raw) is not str:
            raise ValueError("Owner response JSON text required")
        payload = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
        context_digest = session.decision.context.digest.value if session.decision else None
        if (type(payload) is not dict or set(payload) != {"schema", "session_id", "context_digest", "entries"}
                or payload["schema"] != SCHEMA or payload["session_id"] != session.id.value
                or payload["context_digest"] != context_digest or type(payload["entries"]) is not list
                or len(payload["entries"]) > MAX_ACTION_PROPOSALS
                or canonical_bytes(payload).decode() != raw):
            raise ValueError("Invalid owner response envelope")
        records = tuple(_decode_record(entry) for entry in payload["entries"])
        candidate = copy(session)
        candidate.action_owner_responses = records
        validate_action_owner_responses(candidate)
        return records
    except (ValueError, TypeError, KeyError, AttributeError, RecursionError, DomainInvariantError) as exc:
        raise DomainInvariantError("INVALID_STORED_ACTION_OWNER_RESPONSES") from exc


def owner_response_view(record: ActionOwnerResponse) -> dict:
    return {**record.to_payload(), "verification": "CONFIGURED_CREDENTIAL_AT_ADMISSION",
            "legal_identity_verification": "UNVERIFIED", "current_grant_validity": "NOT_RECHECKED",
            "authority_effect": "None"}
