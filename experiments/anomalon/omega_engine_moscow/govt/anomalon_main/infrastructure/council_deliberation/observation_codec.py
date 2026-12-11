"""Persistence of recorded attributions, not participation evidence. AuthorityEffect: None."""

from __future__ import annotations

import json
from copy import deepcopy

from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.council_deliberation.observation_command import (
    OBSERVATION_FIELDS,
)
from omega_engine_governance.domain.council_deliberation.observation_history import (
    observation_payload,
    observation_payload_state,
    session_observation_history,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


def observation_history_view(session: DeliberationSession) -> dict:
    """Return ordered supplied commands and explicitly unordered historical prefixes."""
    try:
        _, unordered = session_observation_history(session)
    except (ValueError, TypeError, KeyError, DomainInvariantError) as exc:
        raise DomainInvariantError("INVALID_OBSERVATIONS") from exc
    return {"entries": deepcopy(session.observation_entries), "unordered": deepcopy(unordered)}


def encode_observations(session: DeliberationSession) -> str:
    try:
        payload = observation_payload(session)
    except (ValueError, TypeError, KeyError, DomainInvariantError) as exc:
        raise DomainInvariantError("INVALID_OBSERVATIONS") from exc
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate observation JSON key")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError("Nonfinite observation JSON value")


def decode_observations(raw: str | None, session_id: str, context_digest: str | None) -> dict:
    if raw is None:
        return {**{name: [] for name in OBSERVATION_FIELDS}, "observation_requests": {},
                "observation_entries": [], "observation_legacy_counts": {name: 0 for name in OBSERVATION_FIELDS},
                "observation_legacy_request_ids": []}
    try:
        payload = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
        return observation_payload_state(payload, session_id, context_digest)
    except (ValueError, TypeError, KeyError, RecursionError, DomainInvariantError) as exc:
        raise DomainInvariantError("INVALID_STORED_OBSERVATIONS") from exc
