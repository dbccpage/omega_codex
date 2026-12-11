"""Native fixture input retains attributed speech without promoting it to votes or conclusions."""

import base64
import hashlib
import json
from copy import deepcopy
from dataclasses import replace
from datetime import timedelta

import pytest

from omega_engine_governance.domain.council_deliberation.fixture_observation import (
    FixtureObservationCommand,
    FixtureObservationInput,
    make_fixture_record,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation.configured_council_statement_authenticator import (
    ConfiguredCouncilStatementAuthenticator,
    StatementGrant,
)
from omega_engine_governance.infrastructure.council_deliberation.configured_vote_authenticator import (
    ConfiguredVoteAuthenticator,
)
from omega_engine_governance.infrastructure.council_deliberation.in_memory_session_store import (
    InMemorySessionStore,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration import (
    test_council_attributed_statements as statements,
)
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import test_council_fixture_observations as fixtures

fixture_host = fixtures.fixture_host
TEXT = "Signed opposition λ\r\nDo not erase the dissent. " + "Exact premise; " * 80 + "TAIL cafe\u0301 😀\r"


def _prepared(host, *, text=TEXT):
    _, config, command, vote_grant = host
    before = fixtures._prepared(host)
    grant = StatementGrant("statement-A", "speaker-A", "A", command["session_id"],
        Digest.sha256(before["context_digest"]), http.NOW + timedelta(hours=1), statements.KEY)
    config = replace(config, statement_authenticator=ConfiguredCouncilStatementAuthenticator((grant,), clock=lambda: http.NOW))
    client = http.client_for(config)
    signed = statements._body(before, kind="OPPOSITION", evidence_digest=None, text=text)
    response = fixtures._post(client, command, "statements", signed)
    assert response.status_code == 200, response.text
    return (client, config, command, vote_grant), signed, response.json()


def _raw(record):
    return {artifact["name"]: base64.b64decode(artifact["content_b64"], validate=True)
            for artifact in record["result"]["artifacts"]}


def _expected_statements(signed):
    return {"provenance": "CONFIGURED_CREDENTIAL_AT_ADMISSION", "legal_identity_verification": "UNVERIFIED",
        "current_grant_validity": "NOT_RECHECKED", "authority_effect": "None", "entries": [
            {"sequence": index + 1, "statement": body, "statement_digest": hashlib.sha256(statements._canonical(body)).hexdigest()}
            for index, body in enumerate(signed)]}


def _snapshot(before, body, command, grant, *, version=2):
    snapshot = {"schema": f"oegov-fixture-input-v{version}", "session_id": command["session_id"],
        "storage_revision": before["storage_revision"], "request_id": body["request_id"],
        "command_digest": fixtures._hash({"schema": "oegov-fixture-observation-command-v1", "session_id": command["session_id"], **body}),
        "status": before["status"], "topic": command["topic"], "context": before["context"], "context_digest": before["context_digest"],
        "motion_text": fixtures.MOTION, "evidence_text": fixtures.EVIDENCE,
        "ballots": [{"scheme": "oegov-ballot-hmac-sha256-v1", **http.ballot(grant, "NAY")}],
        "observations": {"records": before["observations"], "requests": {"retained-dissent": fixtures._hash({
            "schema": "oegov-observation-request-v1", "session_id": command["session_id"], "context_digest": before["context_digest"],
            "kind": "woland_interjection", "text": "Do not silently omit this dissent.", "detail": ""})},
            "entries": before["observation_history"]["entries"], "legacy_counts": {name: 0 for name in before["observations"]},
            "legacy_request_ids": []},
        "attendance": {"guest_vocabulary": "standing-invitations-v1", "provenance": "OPERATOR_REPORTED",
            "identity_verification": "UNVERIFIED", "entries": before["attendance"]["entries"]},
        "prior_fixtures": [], "authority_effect": "None"}
    if version == 2:
        snapshot["statements"] = before["statements"]
    return snapshot


def _input(snapshot, body):
    raw = statements._canonical(snapshot).decode()
    return FixtureObservationInput(snapshot["session_id"], FixtureObservationCommand(
        Digest.sha256(body["context_digest"]), body["expected_storage_revision"], body["request_id"], body["evidence_text"]),
        raw, Digest.sha256(hashlib.sha256(raw.encode()).hexdigest()))


def _native_record(config, snapshot, body, *, sequence=1):
    captured = _input(snapshot, body)
    result = config.fixture_runner.run(captured)
    assert result.is_ok, result
    record = make_fixture_record(captured, result.value, sequence)
    record.validate_for(captured.session_id)
    return record


def _record_payload(record):
    result = record.result
    metadata = {"task_key": result.task_key, "receipt_id": result.receipt_id,
        "native_binary_sha256": result.native_binary_sha256.value, "status": result.status,
        "disposition": result.disposition, "routing_terminal": result.routing_terminal}
    command = {"context_digest": record.command.context_digest.value,
        "expected_storage_revision": record.command.expected_storage_revision,
        "request_id": record.command.request_id, "evidence_text": record.command.evidence_text}
    digest_result = {**metadata, "raw_result_sha256": hashlib.sha256(result.raw_result_json.encode()).hexdigest(),
        "artifacts": [{"name": artifact.name, "sha256": artifact.sha256.value} for artifact in result.artifacts]}
    expected_digest = fixtures._hash({"schema": "oegov-fixture-observation-record-v1", "sequence": record.sequence,
        "command": command, "command_digest": record.command_digest.value,
        "input_digest": record.input_digest.value, "result": digest_result})
    assert record.record_digest.value == expected_digest
    return {"sequence": record.sequence, "command": command, "command_digest": record.command_digest.value,
        "input_json": record.input_json, "input_digest": record.input_digest.value, "record_digest": expected_digest,
        "result": {**metadata, "raw_result_json": result.raw_result_json, "artifacts": [
            {"name": artifact.name, "content_b64": base64.b64encode(artifact.content).decode(), "sha256": artifact.sha256.value}
            for artifact in result.artifacts]}}


def _append(host, view, **changes):
    client, _, command, _ = host
    signed = statements._body(view, **changes)
    response = fixtures._post(client, command, "statements", signed)
    assert response.status_code == 200, response.text
    return signed, response.json()


def test_public_native_fixture_retains_authenticated_statement_and_exact_raw_input(fixture_host):
    host, signed, before = _prepared(fixture_host)
    body = fixtures._body(before)
    after = fixtures._accepted(host, body)
    record, = after["fixture_observations"]
    captured = json.loads(record["input_json"])
    expected = _expected_statements([signed])
    assert captured.get("statements") == expected
    assert captured["schema"] == "oegov-fixture-input-v2"
    assert captured == _snapshot(before, body, host[2], host[3])
    raw = _raw(record)
    summary = json.loads(raw["summary.json"])
    assert summary["carrier_final"]["input_context"] == captured
    assert summary["carrier_final"]["input_context"]["statements"] == expected
    assert record["input_digest"] == hashlib.sha256(record["input_json"].encode()).hexdigest()
    native = host[1].fixture_runner.config
    assert record["result"]["native_binary_sha256"] == native.native_host_sha256.value
    assert record["result"]["native_binary_sha256"] == hashlib.sha256(native.native_host.read_bytes()).hexdigest()
    assert summary["motion_votes_cast"] == 0 and summary["authority_effect"] == "None"
    assert summary["carrier_final"]["input_context_provenance"]["derived_conclusions"] is False
    assert {k: v for k, v in after.items() if k not in {"fixture_observations", "storage_revision"}} == {
        k: v for k, v in before.items() if k not in {"fixture_observations", "storage_revision"}}
    for artifact in record["result"]["artifacts"]:
        assert hashlib.sha256(raw[artifact["name"]]).hexdigest() == artifact["sha256"]


def test_later_statement_and_fixture_preserve_earlier_prefix_and_offline_terminal_replay(fixture_host, monkeypatch):
    host, first_signed, initial = _prepared(fixture_host)
    client, config, command, _ = host
    first_body = fixtures._body(initial)
    first = fixtures._accepted(host, first_body)
    first_record = first["fixture_observations"][0]
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        detached = SqliteSessionStore(uow).get(command["session_id"])
    finally:
        uow.close()
    memory = InMemorySessionStore({command["session_id"]: deepcopy(detached)})
    pending = statements.SignedCouncilStatement.from_payload(statements._body(first, kind="REPLY",
        request_id="memory-provisional-reply", reply_to_request_id=first_signed["request_id"], evidence_digest=None))
    with config.statement_authenticator.authorize(pending):
        assert detached.record_council_statement(pending)
        assert memory.save(detached) == first["storage_revision"] + 1
    assert detached.storage_revision == first["storage_revision"]
    stored = memory.get(command["session_id"])
    assert stored.storage_revision == first["storage_revision"] + 1
    assert stored.statements[-1].statement == pending
    assert [_record_payload(record) for record in stored.fixture_observations] == [first_record]
    reply, spoken = _append(host, first, kind="REPLY", request_id="reply-after-capture",
        reply_to_request_id=first_signed["request_id"], evidence_digest=None, text="Later reply retains its own exact text λ.")
    assert spoken["fixture_observations"] == [first_record]
    second = fixtures._accepted(host, fixtures._body(spoken, request_id="fixture-second"))
    assert second["fixture_observations"][0] == first_record
    second_record = second["fixture_observations"][1]
    assert json.loads(second_record["input_json"])["statements"] == _expected_statements([first_signed, reply])
    assert json.loads(first_record["input_json"])["statements"] == _expected_statements([first_signed])
    assert second_record["input_digest"] != first_record["input_digest"]
    assert json.loads(_raw(second_record)["summary.json"])["carrier_final"]["input_context"]["statements"] == spoken["statements"]
    closed = fixtures._post(client, command, "rejection", {"context_digest": initial["context_digest"],
        "motion_text": fixtures.MOTION, "request_id": "close-after-fixtures"})
    assert closed.status_code == 200, closed.text
    offline = http.client_for(replace(config, fixture_runner=fixtures._ForbiddenRunner(), statement_authenticator=None,
        authenticator=ConfiguredVoteAuthenticator((), clock=lambda: http.NOW)))
    before = fixtures._snapshot(config)
    monkeypatch.setattr(SqliteSessionStore, "save", statements._forbidden)
    assert fixtures._read(offline, command) == closed.json()
    retried = fixtures._post(offline, command, "fixture-observations", first_body, query=True)
    assert retried.status_code == 200 and retried.json() == closed.json()
    assert fixtures._snapshot(config) == before


def test_empty_v2_statement_history_is_explicit_and_native_bound(fixture_host):
    before = fixtures._prepared(fixture_host)
    after = fixtures._accepted(fixture_host, fixtures._body(before))
    record = after["fixture_observations"][0]
    captured = json.loads(record["input_json"])
    assert captured["schema"] == "oegov-fixture-input-v2"
    assert captured["statements"] == _expected_statements([])
    assert json.loads(_raw(record)["summary.json"])["carrier_final"]["input_context"]["statements"] == _expected_statements([])


def test_literal_v1_native_history_stays_byte_identical_and_does_not_invent_statement_coverage(fixture_host, monkeypatch):
    host, _, before = _prepared(fixture_host)
    _, config, command, grant = host
    body = fixtures._body(before)
    legacy = _snapshot(before, body, command, grant, version=1)
    assert "statements" not in legacy
    record = _native_record(config, legacy, body)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        with uow:
            store = SqliteSessionStore(uow)
            session = store.get(command["session_id"])
            session.fixture_observations += (record,)
            store.save(session)
    finally:
        uow.close()
    stored = fixtures._snapshot(config)
    client = http.client_for(replace(config, fixture_runner=fixtures._ForbiddenRunner(), statement_authenticator=None))
    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", statements._forbidden)
        reopened = fixtures._read(client, command)
        retried = fixtures._post(client, command, "fixture-observations", body)
        assert retried.status_code == 200 and retried.json() == reopened
        retained = reopened["fixture_observations"][0]
        assert retained["input_json"] == record.input_json
        assert json.loads(retained["input_json"])["schema"] == "oegov-fixture-input-v1"
        assert "statements" not in json.loads(retained["input_json"])
        assert "statements" not in json.loads(_raw(retained)["summary.json"])["carrier_final"]["input_context"]
        assert fixtures._snapshot(config) == stored
    live = (http.client_for(config), config, command, grant)
    upgraded = fixtures._accepted(live, fixtures._body(reopened, request_id="first-v2-after-legacy"))
    assert upgraded["fixture_observations"][0] == retained
    current = upgraded["fixture_observations"][1]
    captured = json.loads(current["input_json"])
    assert captured["schema"] == "oegov-fixture-input-v2"
    assert captured["statements"] == before["statements"]
    assert captured["prior_fixtures"] == [{"receipt_id": retained["result"]["receipt_id"],
        "input_digest": retained["input_digest"], "record_digest": retained["record_digest"],
        "novella": _raw(retained)["novella.md"].decode()}]
    assert json.loads(_raw(current)["summary.json"])["carrier_final"]["input_context"] == captured


def test_native_v1_suffix_after_v2_capture_is_refused_without_writes(fixture_host):
    host, _, before = _prepared(fixture_host)
    _, config, command, grant = host
    first = fixtures._accepted(host, fixtures._body(before))
    retained = first["fixture_observations"][0]
    body = fixtures._body(first, request_id="impossible-legacy-suffix")
    backward = _snapshot(first, body, command, grant, version=1)
    backward["prior_fixtures"] = [{"receipt_id": retained["result"]["receipt_id"],
        "input_digest": retained["input_digest"], "record_digest": retained["record_digest"],
        "novella": _raw(retained)["novella.md"].decode()}]
    record = _native_record(config, backward, body, sequence=2)
    assert json.loads(next(artifact.content for artifact in record.result.artifacts
                          if artifact.name == "summary.json"))["carrier_final"]["input_context"] == backward
    stored = json.loads(fixtures._snapshot(config)["council_sessions"][0]["fixture_observations_json"])
    stored["entries"].append(_record_payload(record))
    fixtures._sql(config, "UPDATE council_sessions SET fixture_observations_json=?, storage_revision=? WHERE session_id=?",
        (statements._canonical(stored).decode(), first["storage_revision"] + 1, command["session_id"]))
    old = fixtures._snapshot(config)
    client = http.client_for(replace(config, fixture_runner=fixtures._ForbiddenRunner()))
    responses = (fixtures.start.read(client, command), fixtures._post(client, command, "fixture-observations", body))
    for response in responses:
        statements._error(response, "INVALID_STORED_FIXTURE_OBSERVATIONS", 500)
    assert fixtures._snapshot(config) == old


def test_rehashed_native_statement_omission_subset_or_changed_dissent_cannot_replace_the_captured_prefix(fixture_host):
    host, first, initial = _prepared(fixture_host)
    client, config, command, grant = host
    second, before = _append(host, initial, request_id="second-statement", kind="QUESTION", evidence_digest=None,
        text="Which exact part does the objection address?")
    body = fixtures._body(before)
    accepted = fixtures._accepted(host, body)
    original = json.loads(fixtures._snapshot(config)["council_sessions"][0]["fixture_observations_json"])
    captured = json.loads(accepted["fixture_observations"][0]["input_json"])
    assert captured["statements"] == _expected_statements([first, second])
    # Every replacement is independently valid native output; only the source ledger binding is false.
    for mode in ("empty", "subset", "changed-dissent"):
        alternate = deepcopy(captured)
        if mode == "empty":
            alternate["statements"] = _expected_statements([])
        elif mode == "subset":
            alternate["statements"] = _expected_statements([first])
        else:
            changed = statements._body({"session_id": first["session_id"], "context_digest": first["context_digest"],
                "storage_revision": first["expected_storage_revision"]}, kind=first["kind"], evidence_digest=None,
                text=first["text"] + " CHANGED DISSENT")
            alternate["statements"] = _expected_statements([changed, second])
        assert {k: v for k, v in alternate.items() if k != "statements"} == {
            k: v for k, v in captured.items() if k != "statements"}
        replacement = _native_record(config, alternate, body)
        assert replacement.input_digest.value != accepted["fixture_observations"][0]["input_digest"]
        assert replacement.result.receipt_id != accepted["fixture_observations"][0]["result"]["receipt_id"]
        raw_summary = next(artifact.content for artifact in replacement.result.artifacts if artifact.name == "summary.json")
        assert json.loads(raw_summary)["carrier_final"]["input_context"] == alternate
        # Retain actual independently valid native bytes; only the source ledger binding is false.
        corrupted = deepcopy(original)
        corrupted["entries"][0] = _record_payload(replacement)
        fixtures._sql(config, "UPDATE council_sessions SET fixture_observations_json=? WHERE session_id=?",
            (statements._canonical(corrupted).decode(), command["session_id"]))
        snapshot = fixtures._snapshot(config)
        offline = http.client_for(replace(config, fixture_runner=fixtures._ForbiddenRunner()))
        for response in (fixtures.start.read(offline, command), fixtures._post(offline, command, "fixture-observations", body)):
            statements._error(response, "INVALID_STORED_FIXTURE_OBSERVATIONS", 500)
        assert fixtures._snapshot(config) == snapshot
        fixtures._sql(config, "UPDATE council_sessions SET fixture_observations_json=? WHERE session_id=?",
            (statements._canonical(original).decode(), command["session_id"]))
    assert fixtures._read(client, command) == accepted


def test_standalone_v2_statement_shape_digest_scope_revision_and_reply_are_validated(fixture_host):
    host, _, before = _prepared(fixture_host)
    _, config, command, grant = host
    body = fixtures._body(before)
    captured = _snapshot(before, body, command, grant)
    _input(captured, body)
    mutations = []
    for field, value in (("provenance", "OPERATOR_REPORTED"), ("authority_effect", "Execute"), ("entries", None)):
        altered = deepcopy(captured)
        altered["statements"][field] = value
        mutations.append(altered)
    missing = deepcopy(captured)
    del missing["statements"]
    mutations.append(missing)
    for field, value in (("session_id", "foreign"), ("context_digest", "a" * 64), ("seat_id", "absent"),
                         ("expected_storage_revision", before["storage_revision"])):
        altered = deepcopy(captured)
        row = altered["statements"]["entries"][0]
        row["statement"][field] = value
        row["statement_digest"] = fixtures._hash(row["statement"])
        mutations.append(altered)
    for field, value in (("sequence", True), ("sequence", 2), ("statement_digest", "0" * 64)):
        altered = deepcopy(captured)
        altered["statements"]["entries"][0][field] = value
        mutations.append(altered)
    reply = deepcopy(captured)
    row = reply["statements"]["entries"][0]
    row["statement"].update(kind="REPLY", reply_to_request_id="later-statement")
    row["statement_digest"] = fixtures._hash(row["statement"])
    mutations.append(reply)
    before_sql = fixtures._snapshot(config)
    for altered in mutations:
        with pytest.raises(DomainInvariantError) as error:
            _input(altered, body)
        assert error.value.code == "INVALID_FIXTURE_INPUT"
    assert fixtures._snapshot(config) == before_sql


def test_statement_expansion_over_input_byte_limit_refuses_before_native_without_truncation(fixture_host):
    host, _, before = _prepared(fixture_host, text="😀" * 2048)
    _, config, command, grant = host
    for index in range(1, 11):
        _, before = _append(host, before, request_id=f"large-statement-{index}", kind="OPPOSITION",
            evidence_digest=None, text="😀" * 2048)
    body = fixtures._body(before)
    snapshot = _snapshot(before, body, command, grant)
    assert len(statements._canonical(snapshot)) > 262144
    assert all(len(row["statement"]["text"].encode()) == 8192 for row in before["statements"]["entries"])
    offline = http.client_for(replace(config, fixture_runner=fixtures._ForbiddenRunner()))
    old = fixtures._snapshot(config)
    response = fixtures._post(offline, command, "fixture-observations", body)
    statements._error(response, "FIXTURE_INPUT_TOO_LARGE")
    assert fixtures._snapshot(config) == old
    assert fixtures._read(offline, command)["statements"] == before["statements"]
