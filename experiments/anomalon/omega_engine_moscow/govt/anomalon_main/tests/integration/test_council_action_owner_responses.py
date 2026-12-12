"""Scoped owner credentials acknowledge proposals without authorizing execution."""

import hashlib
import hmac
import json
import sqlite3
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from dataclasses import replace
from datetime import timedelta
from threading import Event

import pytest

from omega_engine_governance.domain.council_deliberation.action_owner_response import (
    SignedActionOwnerResponse,
)
from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation.configured_action_owner_response_authenticator import (
    ConfiguredActionOwnerResponseAuthenticator,
    OwnerResponseGrant,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration import test_council_action_proposals as actions
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import (
    test_council_finalization_retries as finalization,
)

KEY = b"owner-response-independent-test-key-123456"


def _canonical(payload):
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def _proposed(path, motion=http.MOTION):
    client, config, grants = finalization._host(path, motion)
    finalization._vote(client, grants)
    assert finalization._finalize(client, motion).status_code == 200
    proposal = actions._body(http.read(client))
    assert actions._post(client, proposal).status_code == 200
    return client, config, proposal


def _body(view, **changes):
    action = view["action_proposals"]["entries"][0]
    payload = {"schema": "oegov-action-owner-response-v1", "session_id": view["session_id"],
        "context_digest": view["context_digest"], "action_id": action["action_id"],
        "proposal_command_digest": action["command_digest"], "principal_id": "owner-principal",
        "grant_id": "owner-grant", "expected_storage_revision": view["storage_revision"],
        "request_id": "owner-response-once", "response": "ACCEPT", **changes}
    return {**payload, "signature": hmac.digest(KEY, _canonical(payload), "sha256").hex()}


@pytest.fixture
def configured(tmp_path):
    client, config, proposal = _proposed(tmp_path / "owner.sqlite")
    view = http.read(client)
    action = view["action_proposals"]["entries"][0]
    grant = OwnerResponseGrant(grant_id="owner-grant", principal_id="owner-principal", session_id=http.SID,
        context_digest=Digest.sha256(view["context_digest"]), action_id=action["action_id"],
        proposal_command_digest=Digest.sha256(action["command_digest"]),
        expires_at=http.NOW + timedelta(hours=1), key=KEY)
    auth = ConfiguredActionOwnerResponseAuthenticator((grant,), clock=lambda: http.NOW)
    config = replace(config, owner_response_authenticator=auth)
    return http.client_for(config), config, proposal, grant


def _post(client, body, *, query=False):
    return client.post("/api/councils/meetings/action-owner-responses" if query else http.BASE + "/action-owner-responses",
                       params={"session_id": http.SID} if query else None, headers=http.HEADERS, json=body)


def _stored(config):
    with closing(sqlite3.connect(config.database_path)) as connection:
        return connection.execute("SELECT action_owner_responses_json FROM council_sessions WHERE session_id=?",
                                  (http.SID,)).fetchone()[0]


def _write_stored(config, raw):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("UPDATE council_sessions SET action_owner_responses_json=? WHERE session_id=?", (raw, http.SID))
        connection.commit()


def _forbidden(*args, **kwargs):
    pytest.fail("Owner annotation reauthenticated votes, audited, executed, or saved during replay")


@pytest.mark.parametrize("choice", ["ACCEPT", "DECLINE"])
@pytest.mark.parametrize("query", [False, True], ids=["path", "query"])
def test_public_owner_response_binds_actual_retained_proposal(configured, monkeypatch, choice, query):
    client, config, _, _ = configured
    before, snapshot = http.read(client), finalization._snapshot(config.database_path)
    body = _body(before, response=choice)
    monkeypatch.setattr(config.authenticator, "verify", _forbidden)
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    response = _post(client, body, query=query)
    assert response.status_code == 200, response.text
    reopened = http.read(http.client_for(config))
    assert reopened == response.json()
    record = {"sequence": 1, "response": body, "response_digest": hashlib.sha256(_canonical(body)).hexdigest()}
    assert json.loads(_stored(config)) == {"schema": "oegov-action-owner-responses-v1", "session_id": http.SID,
        "context_digest": body["context_digest"], "entries": [record]}
    expected = {**before["action_proposals"]["entries"][0],
        "acceptance": "ACCEPTED" if choice == "ACCEPT" else "DECLINED",
        "owner_response": {**record, "verification": "CONFIGURED_CREDENTIAL_AT_ADMISSION",
            "legal_identity_verification": "UNVERIFIED", "current_grant_validity": "NOT_RECHECKED",
            "authority_effect": "None"}}
    assert reopened["action_proposals"]["entries"] == [expected]
    assert reopened["storage_revision"] == before["storage_revision"] + 1
    assert {key: value for key, value in reopened.items() if key not in {"action_proposals", "storage_revision"}} == {
        key: value for key, value in before.items() if key not in {"action_proposals", "storage_revision"}}
    after = finalization._snapshot(config.database_path)
    assert after["governance_events"] == snapshot["governance_events"]
    assert after["governance_outbox"] == snapshot["governance_outbox"]
    for key, value in snapshot["council_sessions"][0].items():
        if key not in {"action_owner_responses_json", "storage_revision", "updated_at"}:
            assert after["council_sessions"][0][key] == value


@pytest.mark.parametrize("state", ["removed", "revoked", "expired"])
def test_historical_replay_and_original_proposal_replay_need_no_current_owner_grant(configured, monkeypatch, state):
    client, config, proposal, grant = configured
    body = _body(http.read(client))
    assert _post(client, body).status_code == 200
    retained, snapshot = http.read(client), finalization._snapshot(config.database_path)
    auth = config.owner_response_authenticator
    if state == "removed":
        auth = None
    elif state == "revoked":
        auth.revoke(grant.grant_id)
    else:
        auth = ConfiguredActionOwnerResponseAuthenticator((grant,), clock=lambda: http.NOW + timedelta(days=1))
    if auth is not None:
        monkeypatch.setattr(auth, "authorize", _forbidden)
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    reopened = http.client_for(replace(config, owner_response_authenticator=auth))
    response = _post(reopened, body, query=True)
    assert response.status_code == 200 and response.json() == retained
    old_proposal = actions._post(reopened, proposal)
    assert old_proposal.status_code == 200 and old_proposal.json() == retained
    assert http.read(reopened) == retained
    assert finalization._snapshot(config.database_path) == snapshot


@pytest.mark.parametrize("attack,code", [
    ("signature", "ACTION_OWNER_RESPONSE_AUTHENTICATION_FAILED"),
    ("grant", "ACTION_OWNER_RESPONSE_GRANT_REFUSED"),
    ("principal", "ACTION_OWNER_RESPONSE_GRANT_SCOPE_MISMATCH"),
    ("revoked", "ACTION_OWNER_RESPONSE_GRANT_REFUSED"),
    ("expired", "ACTION_OWNER_RESPONSE_GRANT_EXPIRED"),
    ("deadline", "ACTION_OWNER_RESPONSE_GRANT_EXPIRED"),
    ("grant-context", "ACTION_OWNER_RESPONSE_GRANT_SCOPE_MISMATCH"),
    ("grant-proposal", "ACTION_OWNER_RESPONSE_GRANT_SCOPE_MISMATCH"),
    ("grant-session", "ACTION_OWNER_RESPONSE_GRANT_SCOPE_MISMATCH"),
    ("grant-action", "ACTION_OWNER_RESPONSE_GRANT_SCOPE_MISMATCH"),
])
def test_fresh_response_requires_current_scoped_owner_credential(configured, attack, code):
    client, config, _, grant = configured
    view = http.read(client)
    changes = {"grant": {"grant_id": "absent"}, "principal": {"principal_id": "another"}}
    body = _body(view, **changes.get(attack, {}))
    if attack == "signature":
        body["signature"] = "0" * 64
    elif attack == "revoked":
        config.owner_response_authenticator.revoke(grant.grant_id)
    elif attack in {"expired", "deadline"}:
        now = grant.expires_at if attack == "deadline" else http.NOW + timedelta(days=1)
        auth = ConfiguredActionOwnerResponseAuthenticator((grant,), clock=lambda: now)
        client = http.client_for(replace(config, owner_response_authenticator=auth))
    elif attack.startswith("grant-"):
        edits = {"grant-context": {"context_digest": Digest.sha256("a" * 64)},
            "grant-proposal": {"proposal_command_digest": Digest.sha256("b" * 64)},
            "grant-session": {"session_id": "foreign"}, "grant-action": {"action_id": "foreign"}}
        wrong = replace(grant, **edits[attack])
        auth = ConfiguredActionOwnerResponseAuthenticator((wrong,), clock=lambda: http.NOW)
        client = http.client_for(replace(config, owner_response_authenticator=auth))
    before = finalization._snapshot(config.database_path)
    actions._error(_post(client, body), code, 403)
    assert finalization._snapshot(config.database_path) == before


def test_missing_owner_authenticator_cannot_admit_fresh_response(configured):
    client, config, _, _ = configured
    body = _body(http.read(client))
    unconfigured = http.client_for(replace(config, owner_response_authenticator=None))
    before = finalization._snapshot(config.database_path)
    actions._error(_post(unconfigured, body), "ACTION_OWNER_RESPONSE_AUTHENTICATOR_UNAVAILABLE", 503)
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("field,value,code", [
    ("context_digest", "a" * 64, "ACTION_OWNER_RESPONSE_CONTEXT_MISMATCH"),
    ("proposal_command_digest", "b" * 64, "ACTION_OWNER_RESPONSE_PROPOSAL_MISMATCH"),
    ("action_id", "missing-action", "ACTION_OWNER_RESPONSE_PROPOSAL_REQUIRED"),
    ("expected_storage_revision", 1, "SESSION_REVISION_CONFLICT"),
    ("session_id", "foreign-session", "DECISION_SCOPE_MISMATCH"),
])
def test_signed_wrong_source_or_stale_revision_cannot_mutate_history(configured, field, value, code):
    client, config, _, _ = configured
    before = finalization._snapshot(config.database_path)
    actions._error(_post(client, _body(http.read(client), **{field: value})), code)
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("change", [{"response": "DECLINE"}, {"signature": "0" * 64},
                                    {"expected_storage_revision": 999}, {"principal_id": "other"}])
def test_retained_request_cannot_be_rebound_even_without_current_authorizer(configured, change):
    client, config, _, _ = configured
    body = _body(http.read(client))
    assert _post(client, body).status_code == 200
    before = finalization._snapshot(config.database_path)
    actions._error(_post(http.client_for(replace(config, owner_response_authenticator=None)), {**body, **change}),
                   "ACTION_OWNER_RESPONSE_REQUEST_CONFLICT")
    assert finalization._snapshot(config.database_path) == before


def test_second_request_cannot_replace_an_existing_owner_response(configured):
    client, config, _, _ = configured
    assert _post(client, _body(http.read(client))).status_code == 200
    before = finalization._snapshot(config.database_path)
    actions._error(_post(client, _body(http.read(client), request_id="replacement", response="DECLINE")),
                   "ACTION_OWNER_RESPONSE_ALREADY_RECORDED")
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("changes", [{"schema": "wrong"}, {"expected_storage_revision": True},
    {"expected_storage_revision": "4"}, {"response": "EXECUTE"}, {"response": True},
    {"signature": "AB" * 32}, {"signature": "bad"}, {"execution": "REQUESTED"}, {"principal_id": None}])
def test_wire_contract_refuses_unknown_fields_coercion_and_noncanonical_proofs(configured, changes):
    client, config, _, _ = configured
    before = finalization._snapshot(config.database_path)
    actions._error(_post(client, {**_body(http.read(client)), **changes}), "INVALID_DECISION_REQUEST", 422)
    assert finalization._snapshot(config.database_path) == before


def test_operator_credential_is_required_before_parsing_or_storage(configured, monkeypatch):
    client, config, _, _ = configured
    before = finalization._snapshot(config.database_path)
    monkeypatch.setattr(SqliteSessionStore, "get", _forbidden)
    response = client.post(http.BASE + "/action-owner-responses", content=b"not-json")
    actions._error(response, "OPERATOR_CREDENTIAL_REQUIRED", 401)
    assert finalization._snapshot(config.database_path) == before


def test_post_write_failure_rolls_back_response_and_retry_is_admitted(configured, monkeypatch):
    client, config, _, _ = configured
    body, before = _body(http.read(client)), finalization._snapshot(config.database_path)
    original = SqliteSessionStore.save

    def failing_save(store, session):
        original(store, session)
        raise sqlite3.IntegrityError("injected private write failure")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", failing_save)
        actions._error(_post(client, body), "DECISION_STORAGE_UNAVAILABLE", 503)
    assert finalization._snapshot(config.database_path) == before
    assert _post(client, body).status_code == 200
    assert len(json.loads(_stored(config))["entries"]) == 1


def test_two_loaded_writers_preserve_first_response_via_store_cas(configured):
    client, config, _, _ = configured
    body = _body(http.read(client))
    first, second = (SqliteGovernanceUnitOfWork(str(config.database_path)) for _ in range(2))
    try:
        stores = [SqliteSessionStore(first), SqliteSessionStore(second)]
        sessions = [store.get(http.SID) for store in stores]
        for index, session in enumerate(sessions):
            alternate = {**body, "request_id": f"writer-{index}"}
            alternate["signature"] = hmac.digest(KEY, _canonical({key: value for key, value in alternate.items()
                                                                if key != "signature"}), "sha256").hex()
            response = SignedActionOwnerResponse.from_payload(alternate)
            with config.owner_response_authenticator.authorize(response):
                session.record_action_owner_response(response)
        with first:
            stores[0].save(sessions[0])
        winner, before = http.read(client), finalization._snapshot(config.database_path)
        with pytest.raises(DomainInvariantError) as error, second:
            stores[1].save(sessions[1])
        assert error.value.code == "SESSION_REVISION_CONFLICT"
        assert http.read(client) == winner
        assert finalization._snapshot(config.database_path) == before
    finally:
        first.close()
        second.close()


def test_local_revocation_waits_for_the_admitted_response_commit(configured, monkeypatch):
    client, config, _, grant = configured
    body = _body(http.read(client))
    entered, release, revoking, revoked = Event(), Event(), Event(), Event()
    order, original = [], SqliteGovernanceUnitOfWork.commit

    def delayed_commit(uow):
        entered.set()
        assert release.wait(5), "Commit was not released"
        original(uow)
        order.append("commit")

    def revoke():
        revoking.set()
        config.owner_response_authenticator.revoke(grant.grant_id)
        order.append("revoked")
        revoked.set()

    monkeypatch.setattr(SqliteGovernanceUnitOfWork, "commit", delayed_commit)
    with ThreadPoolExecutor(max_workers=2) as executor:
        write = executor.submit(_post, client, body)
        try:
            assert entered.wait(5)
            revoke_future = executor.submit(revoke)
            assert revoking.wait(5)
            assert not revoked.wait(0.1), "Revocation escaped the admission/commit critical section"
        finally:
            release.set()
        assert write.result(timeout=10).status_code == 200
        revoke_future.result(timeout=10)
    assert order == ["commit", "revoked"]
    assert http.read(client)["action_proposals"]["entries"][0]["acceptance"] == "ACCEPTED"


@pytest.mark.parametrize("mutation", ["sequence-bool", "gap", "context", "session", "signature", "unknown-field",
                                    "digest", "future-revision", "foreign-proposal", "duplicate-json"])
def test_canonical_stored_corruption_refuses_get_and_retry_without_writes(configured, mutation):
    client, config, _, _ = configured
    body = _body(http.read(client))
    assert _post(client, body).status_code == 200
    stored = json.loads(_stored(config))
    entry = stored["entries"][0]
    edits = {"sequence-bool": (entry, "sequence", True), "gap": (entry, "sequence", 2),
        "context": (stored, "context_digest", "a" * 64), "session": (stored, "session_id", "foreign"),
        "signature": (entry["response"], "signature", "0" * 64), "unknown-field": (entry, "authority", "execution"),
        "digest": (entry, "response_digest", "0" * 64),
        "future-revision": (entry["response"], "expected_storage_revision", body["expected_storage_revision"] + 10),
        "foreign-proposal": (entry["response"], "proposal_command_digest", "b" * 64)}
    if mutation in edits:
        target, key, value = edits[mutation]
        target[key] = value
    if mutation in {"future-revision", "foreign-proposal"}:
        entry["response_digest"] = hashlib.sha256(_canonical(entry["response"])).hexdigest()
    raw = _canonical(stored).decode()
    if mutation == "duplicate-json":
        raw = raw.replace('"entries":', '"entries":[],"entries":', 1)
    _write_stored(config, raw)
    before = finalization._snapshot(config.database_path)
    actions._error(client.get(http.BASE + "/decision", headers=http.HEADERS), "INVALID_STORED_ACTION_OWNER_RESPONSES", 500)
    actions._error(_post(client, body), "INVALID_STORED_ACTION_OWNER_RESPONSES", 500)
    assert finalization._snapshot(config.database_path) == before


def test_nullable_column_migration_does_not_fabricate_owner_acceptance(configured):
    client, config, _, _ = configured
    before = http.read(client)
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("ALTER TABLE council_sessions DROP COLUMN action_owner_responses_json")
        connection.commit()
    assert http.read(http.client_for(config)) == before
    assert _stored(config) is None
    assert before["action_proposals"]["entries"][0]["acceptance"] == "NOT_RECORDED"


def test_valid_response_history_cannot_be_transplanted_to_another_source(configured, tmp_path):
    client, config, _, _ = configured
    body = _body(http.read(client))
    assert _post(client, body).status_code == 200
    raw = _stored(config)
    other, other_config, _ = _proposed(tmp_path / "other.sqlite", "Another exact bounded motion.")
    _write_stored(other_config, raw)
    before = finalization._snapshot(other_config.database_path)
    actions._error(other.get(http.BASE + "/decision", headers=http.HEADERS), "INVALID_STORED_ACTION_OWNER_RESPONSES", 500)
    actions._error(_post(other, body), "INVALID_STORED_ACTION_OWNER_RESPONSES", 500)
    assert finalization._snapshot(other_config.database_path) == before
