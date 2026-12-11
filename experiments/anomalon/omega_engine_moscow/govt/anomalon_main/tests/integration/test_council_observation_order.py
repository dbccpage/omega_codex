"""Persisted observation order controls. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
import sqlite3
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from copy import deepcopy
from threading import Barrier, Lock

import pytest

from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration import test_council_decision_http as decision_http
from omega_engine_governance.tests.integration.test_council_decision_http import (
    BASE,
    HEADERS,
    MOTION,
    SID,
    ballot,
    client_for,
    read,
)
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)

configured = decision_http.configured
FIELDS = ("woland_interjections", "yeshua_proclamations", "divine_revelations", "anomalon_postcards")


def _empty_groups():
    return {name: [] for name in FIELDS}


def _commands(context):
    return [
        {"context_digest": context, "kind": "woland_interjection", "text": "Woland A",
         "satire_notes": "A literal objection: <tag>", "request_id": "ordered-a"},
        {"context_digest": context, "kind": "yeshua_proclamation", "text": "Yeshua B"},
        {"context_digest": context, "kind": "woland_interjection", "text": "Woland C",
         "request_id": "ordered-c"},
    ]


def _entry(command, sequence):
    # Independent wire encoder: no production ObservationCommand or digest helper.
    detail = {
        "woland_interjection": command.get("satire_notes", ""),
        "anomalon_postcard": command.get("coordinates", "Compute Boundary"),
    }.get(command["kind"])
    payload = {
        "schema": "oegov-observation-request-v1", "session_id": SID,
        "context_digest": command["context_digest"], "kind": command["kind"],
        "text": command["text"], "detail": detail,
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    return {"sequence": sequence, "kind": command["kind"], "text": command["text"],
            "detail": detail, "request_id": command.get("request_id"),
            "command_digest": hashlib.sha256(raw).hexdigest()}


def _post(client, command):
    response = client.post(BASE + "/observations", headers=HEADERS, json=command)
    assert response.status_code == 200, response.text
    return response.json()


def _snapshot(config):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.row_factory = sqlite3.Row
        return {
            "session": dict(connection.execute(
                "SELECT * FROM council_sessions WHERE session_id=?", (SID,),
            ).fetchone()),
            "events": [dict(row) for row in connection.execute(
                "SELECT * FROM governance_events ORDER BY event_id",
            )],
            "outbox": [dict(row) for row in connection.execute(
                "SELECT * FROM governance_outbox ORDER BY outbox_id",
            )],
        }


def _store_envelope(config, raw):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute(
            "UPDATE council_sessions SET observations_json=? WHERE session_id=?", (raw, SID),
        )
        connection.commit()


def _stored_envelope(config):
    return json.loads(_snapshot(config)["session"]["observations_json"])


def test_interleaved_observations_reopen_in_recorded_order(configured):
    client, config, _ = configured
    context = read(client)["context_digest"]
    commands = _commands(context)
    expected = [_entry(command, index) for index, command in enumerate(commands, 1)]
    before = read(client)
    for command in commands:
        written = _post(client, command)

    stored = _snapshot(config)
    restored = read(client_for(config))
    assert "observation_history" in restored
    assert restored["observation_history"] == {"entries": expected, "unordered": _empty_groups()}
    assert written == restored
    assert _snapshot(config) == stored
    assert [row["proposition"] for row in restored["observations"]["woland_interjections"]] == [
        "Woland A", "Woland C",
    ]
    assert restored["observations"]["yeshua_proclamations"] == ["Yeshua B"]
    for key in ("context", "ballots", "outcome", "decree", "authority_effect"):
        assert restored[key] == before[key]
    envelope = _stored_envelope(config)
    assert envelope["schema"] == "oegov-observations-v3"
    assert envelope["entries"] == expected
    assert envelope["legacy_counts"] == {name: 0 for name in FIELDS}
    assert envelope["legacy_request_ids"] == []


@pytest.mark.parametrize("terminal", ["resolved", "vetoed"])
def test_replay_and_terminal_refusals_leave_order_and_storage_unchanged(configured, monkeypatch, terminal):
    client, config, grants = configured
    commands = _commands(read(client)["context_digest"])
    for command in commands:
        _post(client, command)
    latest = read(client)
    before = _snapshot(config)
    assert _post(client_for(config), commands[0]) == latest
    assert _snapshot(config) == before
    if terminal == "resolved":
        response = client.post(BASE + "/votes", headers=HEADERS,
                               json={"ballots": [ballot(grant) for grant in grants[:2]]})
        assert response.status_code == 200, response.text
        assert client.post(BASE + "/decision", headers=HEADERS,
                           json={"motion_text": MOTION}).status_code == 200
    else:
        uow = SqliteGovernanceUnitOfWork(str(config.database_path))
        try:
            CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow).veto_session(SID, "Closed")
        finally:
            uow.close()
    terminal_view = read(client)
    assert terminal_view["observation_history"] == latest["observation_history"]
    before = _snapshot(config)
    monkeypatch.setattr(SqliteSessionStore, "save", lambda *args: pytest.fail("Retry saved state"))
    reopened = client_for(config)
    assert _post(reopened, commands[0]) == terminal_view
    for change, code in (
        ({"text": "Changed"}, "OBSERVATION_REQUEST_CONFLICT"),
        ({"context_digest": "f" * 64}, "OBSERVATION_CONTEXT_MISMATCH"),
        ({"request_id": "new-request"}, "SESSION_CLOSED"),
    ):
        response = reopened.post(BASE + "/observations", headers=HEADERS,
                                 json={**commands[0], **change})
        assert response.status_code == 409, response.text
        assert response.json()["detail"]["code"] == code
    assert _snapshot(config) == before


def test_rollback_does_not_consume_an_observation_sequence(configured, monkeypatch):
    client, config, _ = configured
    commands = _commands(read(client)["context_digest"])
    _post(client, commands[0])
    before = _snapshot(config)
    original_save = SqliteSessionStore.save

    def fail_after_save(store, session):
        original_save(store, session)
        raise DomainInvariantError("INJECTED_ORDER_SAVE_FAILURE")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fail_after_save)
        response = client.post(BASE + "/observations", headers=HEADERS, json=commands[1])
        assert response.status_code == 409
        assert response.json()["detail"]["code"] == "INJECTED_ORDER_SAVE_FAILURE"
    assert _snapshot(config) == before
    _post(client_for(config), commands[1])
    final = _post(client, commands[2])
    assert final["observation_history"]["entries"] == [
        _entry(command, index) for index, command in enumerate(commands, 1)
    ]


@pytest.mark.parametrize("status,code", [("RESOLVED", "SESSION_CLOSED"), ("VETOED", "SESSION_VETOED")])
def test_direct_aggregate_preserves_raw_terminal_state_and_observations(configured, status, code):
    _, config, _ = configured
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        session = SqliteSessionStore(uow).get(SID)
    finally:
        uow.close()
    session.status = status
    tracked = ("status", *FIELDS, "observation_entries", "observation_requests",
               "observation_legacy_counts", "observation_legacy_request_ids")
    before = deepcopy({name: getattr(session, name) for name in tracked})

    with pytest.raises(DomainInvariantError) as refused:
        session.woland_interjects("Must not reopen a terminal session")

    assert refused.value.code == code
    assert {name: getattr(session, name) for name in tracked} == before


def _legacy_records():
    return {
        "woland_interjections": [
            {"proposition": "Legacy Woland A", "satire_notes": "",
             "speaker": "Woland & Retinue", "authority_effect": "None"},
            {"proposition": "Legacy Woland C", "satire_notes": "",
             "speaker": "Woland & Retinue", "authority_effect": "None"},
        ],
        "yeshua_proclamations": ["Legacy Yeshua B"],
        "divine_revelations": ["Legacy revelation"],
        "anomalon_postcards": [
            {"text": "Legacy postcard", "coordinates": "Unknown boundary",
             "emitter": "Λ_Ω (The Anomalon)", "authority_effect": "None"},
        ],
    }


def _install_legacy(config, context, schema):
    legacy = _legacy_records()
    old_command = {"context_digest": context, "kind": "woland_interjection",
                   "text": "Legacy Woland A", "request_id": "legacy-a"}
    requests = {"legacy-a": _entry(old_command, 1)["command_digest"]} if schema.endswith("v2") else {}
    envelope = {"schema": schema, "session_id": SID, "context_digest": context, "records": legacy}
    if requests:
        envelope["requests"] = requests
    _store_envelope(config, json.dumps(envelope))
    return legacy, old_command, requests


@pytest.mark.parametrize("schema", ["oegov-observations-v1", "oegov-observations-v2"])
def test_legacy_groups_remain_unordered_when_new_tail_is_recorded(configured, schema):
    client, config, _ = configured
    context = read(client)["context_digest"]
    legacy, old_command, requests = _install_legacy(config, context, schema)
    before = _snapshot(config)
    restored = read(client_for(config))
    assert restored["observation_history"] == {"entries": [], "unordered": legacy}
    assert restored["observations"] == legacy
    assert _snapshot(config) == before

    command = {"context_digest": context, "kind": "yeshua_proclamation", "text": "New Yeshua D",
               "request_id": "new-tail"}
    written = _post(client_for(config), command)
    assert written["observation_history"] == {"entries": [_entry(command, 1)], "unordered": legacy}
    compatible = deepcopy(legacy)
    compatible["yeshua_proclamations"].append("New Yeshua D")
    assert written["observations"] == compatible
    persisted = _stored_envelope(config)
    assert persisted["schema"] == "oegov-observations-v3"
    assert persisted["legacy_counts"] == {key: len(value) for key, value in legacy.items()}
    assert persisted["legacy_request_ids"] == sorted(requests)
    assert persisted["requests"] == {**requests, "new-tail": _entry(command, 1)["command_digest"]}
    assert read(client_for(config)) == written
    if requests:
        before = _snapshot(config)
        assert _post(client_for(config), old_command) == written
        assert _snapshot(config) == before


def test_duplicate_migrated_request_identity_refuses_without_writes(configured):
    client, config, _ = configured
    context = read(client)["context_digest"]
    _install_legacy(config, context, "oegov-observations-v2")
    command = {"context_digest": context, "kind": "yeshua_proclamation", "text": "New tail",
               "request_id": "new-tail"}
    _post(client_for(config), command)
    envelope = _stored_envelope(config)
    assert envelope["legacy_request_ids"] == ["legacy-a"]
    envelope["legacy_request_ids"].append("legacy-a")
    _store_envelope(config, json.dumps(envelope))
    before = _snapshot(config)
    for response in (
        client.get(BASE + "/decision", headers=HEADERS),
        client.post(BASE + "/observations", headers=HEADERS, json=command),
    ):
        assert response.status_code == 500, response.text
        assert response.json()["detail"]["code"] == "INVALID_STORED_OBSERVATIONS"
    assert _snapshot(config) == before


def _corrupt(envelope, mode):
    changes = {
        "duplicate_sequence": lambda: envelope["entries"][1].update(sequence=1),
        "gap_sequence": lambda: envelope["entries"][1].update(sequence=3),
        "boolean_sequence": lambda: envelope["entries"][0].update(sequence=True),
        "reordered_entries": lambda: envelope["entries"].reverse(),
        "foreign_context": lambda: envelope.update(context_digest="f" * 64),
        "foreign_session": lambda: envelope.update(session_id="another-session"),
        "changed_text": lambda: envelope["entries"][0].update(text="Transplanted content"),
        "changed_digest": lambda: envelope["entries"][0].update(command_digest="f" * 64),
        "changed_request": lambda: envelope["requests"].update({"ordered-a": "f" * 64}),
        "missing_request": lambda: envelope["requests"].pop("ordered-a"),
        "unmatched_request": lambda: envelope["requests"].update({"injected": "f" * 64}),
        "legacy_overlap": lambda: envelope["legacy_request_ids"].append("ordered-a"),
        "group_order": lambda: envelope["records"]["woland_interjections"].reverse(),
        "legacy_overflow": lambda: envelope["legacy_counts"].update(woland_interjections=3),
        "legacy_boolean": lambda: envelope["legacy_counts"].update(woland_interjections=True),
        "extra_entry_field": lambda: envelope["entries"][0].update(invented="field"),
    }
    if mode == "duplicate_json_key":
        return json.dumps(envelope).replace('"schema": ', '"schema": "duplicate", "schema": ', 1)
    changes[mode]()
    return json.dumps(envelope)


@pytest.mark.parametrize("mode", [
    "duplicate_sequence", "gap_sequence", "boolean_sequence", "reordered_entries",
    "foreign_context", "foreign_session", "changed_text", "changed_digest",
    "changed_request", "missing_request", "unmatched_request", "legacy_overlap",
    "group_order", "legacy_overflow",
    "legacy_boolean", "extra_entry_field", "duplicate_json_key",
])
def test_corrupt_order_refuses_read_and_append_without_writes(configured, mode):
    client, config, _ = configured
    commands = _commands(read(client)["context_digest"])
    for command in commands:
        _post(client, command)
    envelope = _stored_envelope(config)
    _store_envelope(config, _corrupt(envelope, mode))
    before = _snapshot(config)
    reopened = client_for(config)
    responses = [
        reopened.get(BASE + "/decision", headers=HEADERS),
        reopened.post(BASE + "/observations", headers=HEADERS,
                      json={**commands[0], "request_id": "new-request"}),
    ]
    for response in responses:
        assert response.status_code == 500, response.text
        assert response.json()["detail"]["code"] == "INVALID_STORED_OBSERVATIONS"
    assert _snapshot(config) == before


def test_concurrent_commands_receive_distinct_contiguous_sequences(configured):
    client, config, _ = configured
    context = read(client)["context_digest"]
    commands = _commands(context)[:2]
    ready, initialize = Barrier(2), Lock()

    def submit(index):
        uow = SqliteGovernanceUnitOfWork(str(config.database_path))
        try:
            # Existing schema initialization is serialized; actual transactions race.
            with initialize:
                uow.connection
            ready.wait(timeout=10)
            command = commands[index]
            CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow).record_observation(
                SID, Digest.sha256(context), command["kind"], command["text"],
                command.get("satire_notes"), request_id=command.get("request_id"),
            )
            return command["text"]
        finally:
            uow.close()

    with ThreadPoolExecutor(max_workers=2) as pool:
        assert set(pool.map(submit, (0, 1))) == {"Woland A", "Yeshua B"}
    restored = read(client_for(config))
    entries = restored["observation_history"]["entries"]
    assert [entry["sequence"] for entry in entries] == [1, 2]
    assert {entry["text"] for entry in entries} == {"Woland A", "Yeshua B"}
    by_text = {command["text"]: command for command in commands}
    assert entries == [_entry(by_text[entry["text"]], entry["sequence"]) for entry in entries]
    assert restored["observation_history"]["unordered"] == _empty_groups()
    assert restored["observations"]["yeshua_proclamations"] == ["Yeshua B"]
    assert [row["proposition"] for row in restored["observations"]["woland_interjections"]] == ["Woland A"]
