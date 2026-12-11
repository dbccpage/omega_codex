"""Pure validation of supplied observations and their legacy order boundary. AuthorityEffect: None."""

from __future__ import annotations

from copy import deepcopy
from typing import TYPE_CHECKING

from omega_engine_governance.domain.council_deliberation.decision import require_identifier
from omega_engine_governance.domain.council_deliberation.observation_command import (
    OBSERVATION_FIELDS,
    ObservationCommand,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest

if TYPE_CHECKING:
    from omega_engine_governance.domain.council_deliberation.deliberation_session import (
        DeliberationSession,
    )

def observation_fields(session: DeliberationSession) -> dict:
    return {name: getattr(session, name) for name in OBSERVATION_FIELDS}


def _strings(values) -> bool:
    if not all(type(value) is str for value in values):
        return False
    for value in values:
        value.encode("utf-8")
    return True


def _validate_records(records: dict) -> None:
    if type(records) is not dict or set(records) != set(OBSERVATION_FIELDS):
        raise ValueError("Unexpected observation fields")
    if any(type(records[name]) is not list for name in OBSERVATION_FIELDS):
        raise ValueError("Observation lists required")
    if not _strings(records["yeshua_proclamations"] + records["divine_revelations"]):
        raise ValueError("Text attributions required")
    specifications = (
        ("woland_interjections", {"proposition", "satire_notes", "speaker", "authority_effect"},
         "speaker", "Woland & Retinue"),
        ("anomalon_postcards", {"text", "coordinates", "emitter", "authority_effect"},
         "emitter", "Λ_Ω (The Anomalon)"),
    )
    for name, keys, label_key, label in specifications:
        for record in records[name]:
            if type(record) is not dict or set(record) != keys or not _strings(record.values()):
                raise ValueError("Invalid recorded attribution")
            if record[label_key] != label or record["authority_effect"] != "None":
                raise ValueError("Invalid attribution label or authority")


def _validate_requests(requests: dict) -> None:
    if type(requests) is not dict:
        raise ValueError("Request digest map required")
    for request_id, digest in requests.items():
        require_identifier(request_id)
        if type(digest) is not str or Digest.sha256(digest).value != digest:
            raise ValueError("Canonical request digest required")


def _legacy_prefixes(records: dict, counts: dict) -> dict:
    if type(counts) is not dict or set(counts) != set(OBSERVATION_FIELDS):
        raise ValueError("Legacy group counts required")
    prefixes = {}
    for name, count in counts.items():
        if type(count) is not int or not 0 <= count <= len(records[name]):
            raise ValueError("Invalid legacy group count")
        prefixes[name] = records[name][:count]
    return prefixes


def _entry_command(entry: dict, sequence: int, session_id: str, context_digest: str) -> ObservationCommand:
    keys = {"sequence", "kind", "text", "detail", "request_id", "command_digest"}
    if type(entry) is not dict or set(entry) != keys:
        raise ValueError("Invalid ordered observation fields")
    if type(entry["sequence"]) is not int or entry["sequence"] != sequence:
        raise ValueError("Noncontiguous observation sequence")
    command = ObservationCommand(entry["kind"], entry["text"], entry["detail"])
    if command.detail != entry["detail"]:
        raise ValueError("Noncanonical observation detail")
    if entry["command_digest"] != command.digest(session_id, Digest.sha256(context_digest)):
        raise ValueError("Observation command digest mismatch")
    return command


def _legacy_request_ids(value: list, requests: dict) -> set[str]:
    if type(value) is not list:
        raise ValueError("Legacy request IDs must be a list")
    for request_id in value:
        require_identifier(request_id)
    if value != sorted(set(value)) or not set(value) <= requests.keys():
        raise ValueError("Invalid legacy request IDs")
    return set(value)


def validate_observation_history(
    records: dict, requests: dict, entries: list, counts: dict, legacy_ids: list,
    session_id: str, context_digest: str | None,
) -> dict:
    _validate_records(records)
    _validate_requests(requests)
    unordered = _legacy_prefixes(records, counts)
    known_ids = _legacy_request_ids(legacy_ids, requests)
    if type(entries) is not list or (entries and context_digest is None):
        raise ValueError("Ordered observations require a decision context")
    projected = deepcopy(unordered)
    for sequence, entry in enumerate(entries, 1):
        command = _entry_command(entry, sequence, session_id, context_digest)
        request_id = entry["request_id"]
        if request_id is not None:
            require_identifier(request_id)
            if request_id in known_ids or requests.get(request_id) != entry["command_digest"]:
                raise ValueError("Ordered observation request binding mismatch")
            known_ids.add(request_id)
        name, record = command.grouped_record()
        projected[name].append(record)
    if projected != records or known_ids != requests.keys():
        raise ValueError("Observation history projection mismatch")
    return unordered


def session_observation_history(session: DeliberationSession) -> tuple[dict, dict]:
    records = observation_fields(session)
    counts = session.observation_legacy_counts
    if counts is None:
        if session.observation_entries:
            raise ValueError("Ordered history is missing its legacy boundary")
        counts = {name: len(values) for name, values in records.items()}
    unordered = validate_observation_history(
        records, session.observation_requests, session.observation_entries,
        counts, session.observation_legacy_request_ids, session.id.value,
        session.decision.context.digest.value if session.decision else None,
    )
    return counts, unordered


def observation_payload(session: DeliberationSession) -> dict:
    """Return all supplied records without inventing order for legacy prefixes."""
    counts, _ = session_observation_history(session)
    return {
        "schema": "oegov-observations-v3", "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value if session.decision else None,
        "records": observation_fields(session), "requests": session.observation_requests,
        "entries": session.observation_entries, "legacy_counts": counts,
        "legacy_request_ids": session.observation_legacy_request_ids,
    }


def observation_payload_state(payload: dict, session_id: str, context_digest: str | None) -> dict:
    if type(payload) is not dict:
        raise ValueError("Invalid observation envelope")
    schema = payload.get("schema")
    expected = {"schema", "session_id", "context_digest", "records"}
    if schema in ("oegov-observations-v2", "oegov-observations-v3"):
        expected.add("requests")
    if schema == "oegov-observations-v3":
        expected.update(("entries", "legacy_counts", "legacy_request_ids"))
    if schema not in ("oegov-observations-v1", "oegov-observations-v2", "oegov-observations-v3") or set(payload) != expected:
        raise ValueError("Invalid observation envelope")
    if payload["session_id"] != session_id or payload["context_digest"] != context_digest:
        raise ValueError("Observation envelope binding mismatch")
    records, requests = payload["records"], payload.get("requests", {})
    _validate_records(records)
    _validate_requests(requests)
    entries = payload.get("entries", [])
    counts = payload.get("legacy_counts", {name: len(rows) for name, rows in records.items()})
    legacy_ids = payload.get("legacy_request_ids", sorted(requests))
    validate_observation_history(records, requests, entries, counts, legacy_ids, session_id, context_digest)
    return {**records, "observation_requests": requests, "observation_entries": entries,
            "observation_legacy_counts": counts, "observation_legacy_request_ids": legacy_ids}
