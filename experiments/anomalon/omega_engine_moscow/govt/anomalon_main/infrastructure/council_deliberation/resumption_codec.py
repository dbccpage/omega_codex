"""Strict retained resumption provenance, outside vote receipts. AuthorityEffect: None."""

import json

from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.council_deliberation.resumption_link import ResumptionLink
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

SCHEMA = "oegov-resumption-v1"
_FIELDS = {
    "schema", "source_session_id", "source_context_digest", "source_receipt_digest",
    "profile_id", "profile_digest", "child_context_digest", "request_id", "command_digest",
}


def _unique_fields(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate resumption field")
        result[key] = value
    return result


def _stored_digest(value: object) -> Digest:
    if type(value) is not str or len(value) != 64 or any(c not in "0123456789abcdef" for c in value):
        raise ValueError("Invalid resumption digest")
    return Digest.sha256(value)


def encode_resumption(session: DeliberationSession) -> str | None:
    session.validate_resumption()
    if session.resumption_link is None:
        return None
    return json.dumps({"schema": SCHEMA, **session.resumption_link.to_payload()}, sort_keys=True)


def decode_resumption(raw: str | None) -> ResumptionLink | None:
    if raw is None:
        return None
    try:
        if type(raw) is not str:
            raise ValueError("Expected JSON text")
        record = json.loads(raw, object_pairs_hook=_unique_fields)
        if type(record) is not dict or set(record) != _FIELDS or record["schema"] != SCHEMA:
            raise ValueError("Invalid resumption envelope")
        return ResumptionLink(
            record["source_session_id"], _stored_digest(record["source_context_digest"]),
            _stored_digest(record["source_receipt_digest"]), record["profile_id"],
            _stored_digest(record["profile_digest"]), _stored_digest(record["child_context_digest"]),
            record["request_id"], _stored_digest(record["command_digest"]),
        )
    except (ValueError, TypeError, RecursionError, DomainInvariantError) as exc:
        raise DomainInvariantError("INVALID_STORED_RESUMPTION_LINK") from exc


def resumption_view(session: DeliberationSession) -> dict | None:
    session.validate_resumption()
    return session.resumption_link.to_payload() if session.resumption_link is not None else None
