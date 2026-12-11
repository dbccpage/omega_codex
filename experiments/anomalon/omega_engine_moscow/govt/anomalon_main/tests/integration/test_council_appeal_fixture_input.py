"""Appeal fixtures retain the bound proceeding without inventing source participation."""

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
    build_fixture_input,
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
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration import test_council_appeals as appeals
from omega_engine_governance.tests.integration import (
    test_council_attributed_statements as statements,
)
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import test_council_fixture_observations as fixtures

fixture_host = fixtures.fixture_host
CHILD_TEXT = "Child opposition λ\r\nKeep <script>literal text</script> and cafe\u0301.\r"


def _body(child, request_id="appeal-fixture"):
    return {"context_digest": child["context_digest"], "expected_storage_revision": child["storage_revision"],
        "request_id": request_id, "evidence_text": child["appeal_link"]["evidence_text"]}


def _capture(client, child, body):
    response = appeals._post(client, child["session_id"], "fixture-observations", body)
    assert response.status_code == 200, response.text
    return response.json()


def _raw(record):
    return {item["name"]: base64.b64decode(item["content_b64"], validate=True) for item in record["result"]["artifacts"]}


def _command(body):
    return FixtureObservationCommand(Digest.sha256(body["context_digest"]), body["expected_storage_revision"],
        body["request_id"], body["evidence_text"])


def _input(snapshot, body):
    raw = appeals._canonical(snapshot)
    return FixtureObservationInput(snapshot["session_id"], _command(body), raw,
        Digest.sha256(hashlib.sha256(raw.encode()).hexdigest()))


def _built(config, child, body):
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        session = SqliteSessionStore(uow).get(child["session_id"])
        return json.loads(build_fixture_input(session, _command(body)).snapshot_json)
    finally:
        uow.close()


def _native_record(config, snapshot, body, sequence):
    captured = _input(snapshot, body)
    result = config.fixture_runner.run(captured)
    assert result.is_ok, result
    record = make_fixture_record(captured, result.value, sequence)
    assert json.loads(_raw(record.to_payload())["summary.json"])["carrier_final"]["input_context"] == snapshot
    return record


def _with_source_fixture(host):
    case = appeals._case(host, phase="active")
    source = _capture(case.client, case.source, fixtures._body(case.source))
    assert json.loads(source["fixture_observations"][0]["input_json"])["schema"] == "oegov-fixture-input-v2"
    voted = appeals._post(case.client, case.source["session_id"], "votes", {"ballots": [http.ballot(case.grant)]})
    assert voted.status_code == 200, voted.text
    final = appeals._post(case.client, case.source["session_id"], "decision",
        {"motion_text": case.command["motion_text"], "request_id": "source-final"})
    assert final.status_code == 200, final.text
    case.source = final.json()
    return case, appeals._accepted(case)


def _speaking_client(case, child):
    _, vote_grant = appeals._child_auth(case, child)
    speaker = StatementGrant("statement-new-seat", "speaker-new-seat", "new-seat", child["session_id"],
        Digest.sha256(child["context_digest"]), http.NOW + timedelta(hours=1), statements.KEY)
    config = replace(case.config, authenticator=ConfiguredVoteAuthenticator((vote_grant,), clock=lambda: http.NOW),
        statement_authenticator=ConfiguredCouncilStatementAuthenticator((speaker,), clock=lambda: http.NOW))
    return http.client_for(config), config, vote_grant


def _speak(client, child, **changes):
    signed = statements._body(child, seat="new-seat", kind="OPPOSITION", evidence_digest=None, text=CHILD_TEXT, **changes)
    response = appeals._post(client, child["session_id"], "statements", signed)
    assert response.status_code == 200, response.text
    return signed, response.json()


def _stored(config, child):
    row = next(row for row in fixtures._snapshot(config)["council_sessions"] if row["session_id"] == child["session_id"])
    return json.loads(row["fixture_observations_json"])


def _write_records(config, child, payload, revision=None):
    fixtures._sql(config, "UPDATE council_sessions SET fixture_observations_json=?,storage_revision=? WHERE session_id=?",
        (appeals._canonical(payload), revision or child["storage_revision"], child["session_id"]))


def _refused_reads(config, child, body, code="INVALID_STORED_FIXTURE_OBSERVATIONS"):
    client = http.client_for(replace(config, fixture_runner=fixtures._ForbiddenRunner()))
    before = fixtures._snapshot(config)
    get = client.get(appeals.start.PREFIX + "/decision", params={"session_id": child["session_id"]}, headers=http.HEADERS)
    replay = appeals._post(client, child["session_id"], "fixture-observations", body)
    for response in (get, replay):
        appeals._error(response, code, 500)
    assert fixtures._snapshot(config) == before


def test_public_native_appeal_fixture_retains_the_complete_bound_link(fixture_host):
    case, child = _with_source_fixture(fixture_host)
    client, config, grant = _speaking_client(case, child)
    signed, child = _speak(client, child)
    voted = appeals._post(client, child["session_id"], "votes", {"ballots": [http.ballot(grant, "NAY")]})
    assert voted.status_code == 200, voted.text
    child = voted.json()
    before = fixtures._snapshot(config)
    after = _capture(client, child, _body(child))
    record, = after["fixture_observations"]
    captured = json.loads(record["input_json"])
    assert captured.get("appeal_link") == child["appeal_link"]
    assert captured["schema"] == "oegov-fixture-input-v3"
    source = captured["appeal_link"]["source"]
    assert source == appeals._source_snapshot(case)
    assert source["statements"]["entries"][0]["statement"]["text"] == "Exact authenticated dissent λ\r\nKeep it.\r"
    assert source["fixture_observations"] == case.source["fixture_observations"]
    assert source["fixture_observations"][0]["command"]["evidence_text"] == fixtures.EVIDENCE
    assert captured["appeal_link"]["command"]["new_evidence_text"] == appeals.NEW_EVIDENCE
    assert source["decision"]["ballots"] == [{"scheme": "oegov-ballot-hmac-sha256-v1", **http.ballot(case.grant)}]
    assert captured["ballots"] == [{"scheme": "oegov-ballot-hmac-sha256-v1", **http.ballot(grant, "NAY")}]
    assert captured["statements"] == child["statements"]
    assert captured["statements"]["entries"] == [{"sequence": 1, "statement": signed, "statement_digest": appeals._hash(signed)}]
    assert captured["motion_text"] == child["motion_text"] and captured["evidence_text"] == child["appeal_link"]["evidence_text"]
    raw = _raw(record)
    summary = json.loads(raw["summary.json"])
    assert summary["carrier_final"]["input_context"] == captured
    assert record["input_digest"] == hashlib.sha256(record["input_json"].encode()).hexdigest()
    assert summary["motion_votes_cast"] == 0 and summary["authority_effect"] == "None"
    assert summary["carrier_final"]["input_context_provenance"]["derived_conclusions"] is False
    native = config.fixture_runner.config
    assert record["result"]["native_binary_sha256"] == native.native_host_sha256.value == hashlib.sha256(native.native_host.read_bytes()).hexdigest()
    for artifact in record["result"]["artifacts"]:
        assert hashlib.sha256(raw[artifact["name"]]).hexdigest() == artifact["sha256"]
    assert {k: v for k, v in after.items() if k not in {"fixture_observations", "storage_revision"}} == {
        k: v for k, v in child.items() if k not in {"fixture_observations", "storage_revision"}}
    now = fixtures._snapshot(config)
    assert now["governance_events"] == before["governance_events"] and now["governance_outbox"] == before["governance_outbox"]
    assert next(row for row in now["council_sessions"] if row["session_id"] == case.source["session_id"]) == before["council_sessions"][0]


def test_later_child_statement_and_terminal_replay_preserve_custody_without_source_or_runner(fixture_host, monkeypatch):
    case = appeals._case(fixture_host)
    child = appeals._accepted(case)
    client, config, _ = _speaking_client(case, child)
    first_body = _body(child)
    first = _capture(client, child, first_body)
    signed, spoken = _speak(client, first)
    second = _capture(client, spoken, _body(spoken, "after-child-statement"))
    assert second["fixture_observations"][0] == first["fixture_observations"][0]
    old_input = json.loads(first["fixture_observations"][0]["input_json"])
    new_input = json.loads(second["fixture_observations"][1]["input_json"])
    assert old_input["statements"]["entries"] == []
    assert new_input["statements"]["entries"][0]["statement"] == signed
    assert old_input["appeal_link"] == new_input["appeal_link"] == child["appeal_link"]
    closed = appeals._post(client, child["session_id"], "no-quorum", {"context_digest": child["context_digest"],
        "motion_text": child["motion_text"], "request_id": "closed-after-capture"})
    assert closed.status_code == 200, closed.text
    fixtures._sql(config, "DELETE FROM council_sessions WHERE session_id=?", (case.source["session_id"],))
    offline = http.client_for(replace(config, profiles=(), fixture_runner=fixtures._ForbiddenRunner(),
        statement_authenticator=None, authenticator=ConfiguredVoteAuthenticator((), clock=lambda: http.NOW)))
    before = fixtures._snapshot(config)
    monkeypatch.setattr(SqliteSessionStore, "save", appeals._forbidden)
    assert appeals._read(offline, child["session_id"]) == closed.json()
    replay = appeals._post(offline, child["session_id"], "fixture-observations", first_body)
    assert replay.status_code == 200 and replay.json() == closed.json()
    assert fixtures._snapshot(config) == before


def test_native_legacy_v2_appeal_upgrades_to_v3_but_cannot_downgrade_again(fixture_host):
    case = appeals._case(fixture_host)
    child = appeals._accepted(case)
    body = _body(child)
    legacy = _built(case.config, child, body)
    assert legacy.pop("appeal_link") == child["appeal_link"]
    legacy["schema"] = "oegov-fixture-input-v2"
    record = _native_record(case.config, legacy, body, 1)
    uow = SqliteGovernanceUnitOfWork(str(case.config.database_path))
    try:
        with uow:
            store = SqliteSessionStore(uow)
            session = store.get(child["session_id"])
            session.fixture_observations = (record,)
            store.save(session)
    finally:
        uow.close()
    offline = http.client_for(replace(case.config, fixture_runner=fixtures._ForbiddenRunner()))
    before = fixtures._snapshot(case.config)
    reopened = appeals._read(offline, child["session_id"])
    replay = appeals._post(offline, child["session_id"], "fixture-observations", body)
    assert replay.status_code == 200 and replay.json() == reopened
    assert reopened["fixture_observations"] == [record.to_payload()]
    assert "appeal_link" not in json.loads(reopened["fixture_observations"][0]["input_json"])
    assert fixtures._snapshot(case.config) == before
    upgraded = _capture(http.client_for(case.config), reopened, _body(reopened, "first-v3"))
    assert upgraded["fixture_observations"][0] == record.to_payload()
    assert json.loads(upgraded["fixture_observations"][1]["input_json"])["appeal_link"] == child["appeal_link"]
    backward_body = _body(upgraded, "impossible-v2-suffix")
    backward = _built(case.config, upgraded, backward_body)
    del backward["appeal_link"]
    backward["schema"] = "oegov-fixture-input-v2"
    suffix = _native_record(case.config, backward, backward_body, 3)
    payload = _stored(case.config, upgraded)
    payload["entries"].append(suffix.to_payload())
    _write_records(case.config, upgraded, payload, upgraded["storage_revision"] + 1)
    _refused_reads(case.config, upgraded, backward_body)


def test_standalone_v3_rehashing_cannot_hide_missing_changed_or_foreign_appeal(fixture_host):
    case = appeals._case(fixture_host)
    child = appeals._accepted(case)
    body = _body(child)
    snapshot = _built(case.config, child, body)
    _input(snapshot, body)
    sibling = appeals._accepted(case, appeals._body(case, child_session_id="sibling", request_id="sibling-request"))
    mutations = []
    for link in (None, {}, sibling["appeal_link"]):
        changed = deepcopy(snapshot)
        changed["appeal_link"] = link
        mutations.append(changed)
    for field in ("source_snapshot_digest", "command_digest", "child_context_digest", "link_digest"):
        changed = deepcopy(snapshot)
        changed["appeal_link"][field] = "0" * 64
        mutations.append(changed)
    changed = deepcopy(snapshot)
    changed["appeal_link"]["source"]["statements"]["entries"][0]["statement"]["text"] += " ERASED ORIGINAL"
    changed["appeal_link"]["source_snapshot_digest"] = appeals._hash(changed["appeal_link"]["source"])
    changed["appeal_link"]["link_digest"] = appeals._hash({k: v for k, v in changed["appeal_link"].items() if k != "link_digest"})
    mutations.append(changed)
    before = fixtures._snapshot(case.config)
    for changed in mutations:
        assert appeals._hash(changed) != appeals._hash(snapshot)
        with pytest.raises(DomainInvariantError) as error:
            _input(changed, body)
        assert error.value.code == "INVALID_FIXTURE_APPEAL"
    missing = deepcopy(snapshot)
    del missing["appeal_link"]
    with pytest.raises(DomainInvariantError) as error:
        _input(missing, body)
    assert error.value.code == "INVALID_FIXTURE_INPUT"
    unbound = deepcopy(snapshot)
    del unbound["context"]["appeal_binding"]
    unbound["context_digest"] = appeals._hash({"context": unbound["context"], "policy": appeals.jurisdiction.POLICY})
    unbound_body = {**body, "context_digest": unbound["context_digest"]}
    unbound["command_digest"] = appeals._hash({"schema": "oegov-fixture-observation-command-v1", "session_id": child["session_id"], **unbound_body})
    with pytest.raises(DomainInvariantError) as error:
        _input(unbound, unbound_body)
    assert error.value.code == "INVALID_FIXTURE_APPEAL"
    coerced = deepcopy(snapshot)
    coerced["context"]["motion_revision"] = 1.0
    coerced["context_digest"] = appeals._hash({"context": coerced["context"], "policy": appeals.jurisdiction.POLICY})
    coerced["appeal_link"]["child_context_digest"] = coerced["context_digest"]
    coerced["appeal_link"]["link_digest"] = appeals._hash({k: v for k, v in coerced["appeal_link"].items() if k != "link_digest"})
    coerced_body = {**body, "context_digest": coerced["context_digest"]}
    coerced["command_digest"] = appeals._hash({"schema": "oegov-fixture-observation-command-v1", "session_id": child["session_id"], **coerced_body})
    with pytest.raises(DomainInvariantError) as error:
        _input(coerced, coerced_body)
    assert error.value.code == "INVALID_FIXTURE_APPEAL"
    assert fixtures._snapshot(case.config) == before


def test_rehashed_stored_link_corruption_refuses_get_and_exact_replay_without_running(fixture_host):
    case = appeals._case(fixture_host)
    child = appeals._accepted(case)
    body = _body(child)
    after = _capture(case.client, child, body)
    original = _stored(case.config, after)
    for mode in ("missing", "dissent", "child-scope"):
        corrupted = deepcopy(original)
        record = corrupted["entries"][0]
        captured = json.loads(record["input_json"])
        if mode == "missing":
            del captured["appeal_link"]
        elif mode == "dissent":
            captured["appeal_link"]["source"]["statements"]["entries"][0]["statement"]["text"] += " CHANGED"
        else:
            captured["appeal_link"]["command"]["child_session_id"] = "foreign"
        record["input_json"] = appeals._canonical(captured)
        record["input_digest"] = appeals._hash(captured)
        result = record["result"]
        result_hashes = {key: result[key] for key in ("task_key", "receipt_id", "native_binary_sha256", "status", "disposition", "routing_terminal")}
        result_hashes.update(raw_result_sha256=hashlib.sha256(result["raw_result_json"].encode()).hexdigest(),
            artifacts=[{"name": artifact["name"], "sha256": artifact["sha256"]} for artifact in result["artifacts"]])
        record["record_digest"] = appeals._hash({"schema": "oegov-fixture-observation-record-v1",
            **{key: record[key] for key in ("sequence", "command", "command_digest", "input_digest")}, "result": result_hashes})
        _write_records(case.config, after, corrupted)
        _refused_reads(case.config, after, body)
    _write_records(case.config, after, original)
    assert appeals._read(http.client_for(case.config), child["session_id"]) == after


def test_large_valid_appeal_refuses_before_runner_instead_of_truncating(fixture_host):
    case = appeals._case(fixture_host)
    new_text = "😀" * 16384
    assert len(new_text.encode()) == 65536
    child = appeals._accepted(case, appeals._body(case, reason="😀" * 2048, new_evidence_text=new_text))
    assert len(appeals._canonical(child["appeal_link"]).encode()) > 210000
    # Valid statement text expands in canonical ASCII JSON on top of the full retained appeal.
    client, config, _ = _speaking_client(case, child)
    for index in range(3):
        signed = statements._body(child, seat="new-seat", request_id=f"large-{index}", kind="OPPOSITION",
            evidence_digest=None, text="😀" * 2048)
        response = appeals._post(client, child["session_id"], "statements", signed)
        assert response.status_code == 200, response.text
        child = response.json()
    body = _body(child)
    offline = http.client_for(replace(config, fixture_runner=fixtures._ForbiddenRunner()))
    before = fixtures._snapshot(config)
    response = appeals._post(offline, child["session_id"], "fixture-observations", body)
    appeals._error(response, "FIXTURE_INPUT_TOO_LARGE")
    assert fixtures._snapshot(config) == before
    assert appeals._read(offline, child["session_id"]) == child


def test_appeal_input_depth_limit_precedes_retained_link_processing(fixture_host):
    case = appeals._case(fixture_host)
    child = appeals._accepted(case)
    body = _body(child)
    captured = _built(case.config, child, body)
    nested = {"prior_appeal": None}
    for _ in range(33):
        nested = {"prior_appeal": nested}
    captured["appeal_link"]["source"]["prior_appeal"] = nested
    assert len(appeals._canonical(captured).encode()) < 262144
    before = fixtures._snapshot(case.config)
    with pytest.raises(DomainInvariantError) as error:
        _input(captured, body)
    assert error.value.code == "FIXTURE_INPUT_TOO_LARGE"
    assert fixtures._snapshot(case.config) == before


def test_second_appeal_retains_and_reopens_a_source_with_a_v3_native_fixture(fixture_host):
    case = appeals._case(fixture_host)
    first_child = appeals._accepted(case)
    client, config, grant = _speaking_client(case, first_child)
    captured_parent = _capture(client, first_child, _body(first_child))
    parent_record, = captured_parent["fixture_observations"]
    assert json.loads(parent_record["input_json"])["appeal_link"] == first_child["appeal_link"]
    voted = appeals._post(client, first_child["session_id"], "votes", {"ballots": [http.ballot(grant)]})
    assert voted.status_code == 200, voted.text
    closed = appeals._post(client, first_child["session_id"], "decision",
        {"motion_text": first_child["motion_text"], "request_id": "first-appeal-final"})
    assert closed.status_code == 200, closed.text
    before = fixtures._snapshot(config)
    case.source, case.client, case.config = closed.json(), client, config
    grandchild = appeals._accepted(case, appeals._body(case, target="Root", child_session_id="second-appeal",
        request_id="second-appeal-once", motion_id="second-appeal-motion", new_evidence_text="Second new evidence λ\r\nExact tail.\r"))
    source = grandchild["appeal_link"]["source"]
    assert source["fixture_observations"] == [parent_record]
    assert source["prior_appeal"] == first_child["appeal_link"]
    assert source["decision"]["ballots"] == [{"scheme": "oegov-ballot-hmac-sha256-v1", **http.ballot(grant)}]
    reopened = appeals._read(http.client_for(config), grandchild["session_id"])
    assert reopened == grandchild
    after = _capture(http.client_for(config), grandchild, _body(grandchild, "grandchild-fixture"))
    record, = after["fixture_observations"]
    captured = json.loads(record["input_json"])
    assert captured["schema"] == "oegov-fixture-input-v3"
    assert captured["appeal_link"] == grandchild["appeal_link"]
    assert json.loads(_raw(record)["summary.json"])["carrier_final"]["input_context"] == captured
    assert captured["appeal_link"]["source"]["fixture_observations"][0] == parent_record
    assert captured["appeal_link"]["source"]["prior_appeal"]["source"]["statements"]["entries"][0]["statement"]["text"] == "Exact authenticated dissent λ\r\nKeep it.\r"
    assert appeals._read(http.client_for(config), grandchild["session_id"]) == after
    final = fixtures._snapshot(config)
    assert final["council_sessions"][:len(before["council_sessions"])] == before["council_sessions"]
