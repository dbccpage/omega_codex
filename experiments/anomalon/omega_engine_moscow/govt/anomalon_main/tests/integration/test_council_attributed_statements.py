"""Scoped attributed statements preserve signed text without supplying votes or authority."""

import hashlib
import hmac
import json
import sqlite3
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from dataclasses import replace
from datetime import timedelta
from fractions import Fraction
from threading import Event

import pytest

from omega_engine_governance.domain.council_deliberation.council_statement import (
    SignedCouncilStatement,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilSeat,
    DecisionContext,
    SeatRole,
)
from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.frontend.api.council_decisions import DecisionApiConfig
from omega_engine_governance.infrastructure.council_deliberation.configured_council_statement_authenticator import (
    ConfiguredCouncilStatementAuthenticator,
    StatementGrant,
)
from omega_engine_governance.infrastructure.council_deliberation.configured_vote_authenticator import (
    ConfiguredVoteAuthenticator,
    SeatGrant,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import (
    test_council_finalization_retries as finalization,
)
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)

KEY = b"independent-statement-test-key-1234567890"


def _canonical(payload):
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def _body(view, *, seat="A", **changes):
    payload = {"schema": "oegov-council-statement-v1", "session_id": view["session_id"],
        "context_digest": view["context_digest"], "principal_id": f"speaker-{seat}", "seat_id": seat,
        "grant_id": f"statement-{seat}", "expected_storage_revision": view["storage_revision"],
        "request_id": "statement-once", "kind": "EVIDENCE", "text": "Exact evidence λ\r\n<script>literal()</script>",
        "evidence_digest": hashlib.sha256(b"independent evidence").hexdigest(), "reply_to_request_id": None, **changes}
    return {**payload, "signature": hmac.digest(KEY, _canonical(payload), "sha256").hex()}


def _post(client, body, *, query=True, sid=http.SID):
    return client.post("/api/councils/meetings/statements" if query else f"/api/councils/meetings/{sid}/statements",
                       params={"session_id": sid} if query else None,
                       headers={**http.HEADERS, "Content-Type": "application/json"}, content=_canonical(body))


@pytest.fixture
def configured(tmp_path):
    context = DecisionContext(council_id="LogosTechne", roster_revision="statement-roster",
        seats=(CouncilSeat("A", Fraction(1)), CouncilSeat("B", Fraction(1)),
               CouncilSeat("observer", Fraction(0), SeatRole.OBSERVER), CouncilSeat("recused", Fraction(1), recused=True)),
        motion_id="statement-motion", motion_revision=1, motion_digest=http.digest(http.MOTION),
        evidence_digest=http.digest("source-evidence"), contract_digest=http.digest("contract"), policy_id="standard-proposal-v1")
    vote_grants = tuple(SeatGrant(f"vote-{seat.seat_id}", f"voter-{seat.seat_id}", seat.seat_id, http.SID, context.digest,
        http.NOW + timedelta(hours=1), KEY) for seat in context.seats)
    grants = tuple(StatementGrant(grant_id=f"statement-{seat.seat_id}", principal_id=f"speaker-{seat.seat_id}",
        seat_id=seat.seat_id, session_id=http.SID, context_digest=context.digest,
        expires_at=http.NOW + timedelta(hours=1), key=KEY) for seat in context.seats)
    auth = ConfiguredCouncilStatementAuthenticator(grants, clock=lambda: http.NOW)
    voting = ConfiguredVoteAuthenticator(vote_grants, clock=lambda: http.NOW)
    path = tmp_path / "statements.sqlite"
    uow = SqliteGovernanceUnitOfWork(str(path))
    try:
        workflow = CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow, authenticator=voting)
        for sid in (http.SID, "untouched-session"):
            workflow.convene_session(context.council_id, "Statement continuity", sid, context=context, motion_text=http.MOTION)
    finally:
        uow.close()
    config = DecisionApiConfig(path, http.TOKEN, voting, statement_authenticator=auth)
    return http.client_for(config), config, grants, vote_grants


def _error(response, code, status=409):
    assert response.status_code == status, response.text
    assert response.json() == {"detail": {"code": code}}


def _forbidden(*args, **kwargs):
    pytest.fail("Statement boundary called an unrelated authority, saved during replay, or used a refused request")


def _stored(config):
    with closing(sqlite3.connect(config.database_path)) as connection:
        return connection.execute("SELECT statements_json FROM council_sessions WHERE session_id=?", (http.SID,)).fetchone()[0]


def _write(config, raw, *, sid=http.SID):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("UPDATE council_sessions SET statements_json=? WHERE session_id=?", (raw, sid))
        connection.commit()


@pytest.mark.parametrize("query", [False, True], ids=["path", "query"])
def test_public_statement_retains_exact_signed_text_and_reopens(configured, monkeypatch, query):
    client, config, _, _ = configured
    before, snapshot = http.read(client), finalization._snapshot(config.database_path)
    body = _body(before)
    monkeypatch.setattr(config.authenticator, "verify", _forbidden)
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    response = _post(client, body, query=query)
    assert response.status_code == 200, response.text
    after = http.read(http.client_for(config))
    assert after == response.json()
    record = {"sequence": 1, "statement": body, "statement_digest": hashlib.sha256(_canonical(body)).hexdigest()}
    assert after["statements"] == {"provenance": "CONFIGURED_CREDENTIAL_AT_ADMISSION", "legal_identity_verification": "UNVERIFIED",
        "current_grant_validity": "NOT_RECHECKED", "authority_effect": "None", "entries": [record]}
    assert json.loads(_stored(config)) == {"schema": "oegov-council-statements-v1", "session_id": http.SID,
        "context_digest": body["context_digest"], "entries": [record]}
    assert after["storage_revision"] == before["storage_revision"] + 1
    assert {k: v for k, v in after.items() if k not in {"statements", "storage_revision"}} == {
        k: v for k, v in before.items() if k not in {"statements", "storage_revision"}}
    saved = finalization._snapshot(config.database_path)
    assert saved["governance_events"] == snapshot["governance_events"]
    assert saved["governance_outbox"] == snapshot["governance_outbox"]
    assert saved["council_sessions"][1] == snapshot["council_sessions"][1]
    assert {k: v for k, v in saved["council_sessions"][0].items() if k not in {"statements_json", "storage_revision", "updated_at"}} == {
        k: v for k, v in snapshot["council_sessions"][0].items() if k not in {"statements_json", "storage_revision", "updated_at"}}


def test_statement_kinds_have_one_sequence_and_reply_targets_an_exact_earlier_request(configured):
    client, config, _, _ = configured
    bodies = []
    for index, kind in enumerate(("QUESTION", "OPPOSITION", "EVIDENCE", "REPLY")):
        body = _body(http.read(client), kind=kind, request_id=f"statement-{index}",
            evidence_digest=http.digest("evidence").value if kind == "EVIDENCE" else None,
            reply_to_request_id="statement-0" if kind == "REPLY" else None)
        assert _post(client, body, query=bool(index % 2)).status_code == 200
        bodies.append(body)
    assert http.read(http.client_for(config))["statements"]["entries"] == [
        {"sequence": index + 1, "statement": body, "statement_digest": hashlib.sha256(_canonical(body)).hexdigest()}
        for index, body in enumerate(bodies)]


@pytest.mark.parametrize("seat", ["observer", "recused"])
def test_observer_and_recused_statements_do_not_create_votes_quorum_or_change_the_receipt(configured, seat):
    client, config, _, votes = configured
    body = _body(http.read(client), seat=seat, kind="OPPOSITION", evidence_digest=None)
    assert _post(client, body).status_code == 200
    spoken = http.read(client)
    assert spoken["outcome"] == "NO_QUORUM" and spoken["ballots"] == [] and spoken["status"] == "CONVENED"
    _error(client.post(http.BASE + "/votes", headers=http.HEADERS,
        json={"ballots": [http.ballot(next(grant for grant in votes if grant.seat_id == seat))]}), "INELIGIBLE_VOTER")
    finalization._vote(client, votes[:2])
    assert finalization._finalize(client).status_code == 200
    resolved = http.read(http.client_for(config))
    expected = {"schema": "oegov-standard-decision-v1", "session_id": http.SID,
        "context_digest": resolved["context_digest"],
        "ballots": [{"scheme": "oegov-ballot-hmac-sha256-v1", **http.ballot(grant)} for grant in votes[:2]],
        "outcome": "SUPPORTED_PROPOSAL", "authority_effect": "None"}
    assert resolved["decree"]["receipt_digest"] == hashlib.sha256(_canonical(expected)).hexdigest()
    assert resolved["statements"] == spoken["statements"]


@pytest.mark.parametrize("state", ["removed", "revoked", "expired"])
def test_closed_historical_statement_retry_needs_no_current_grant_or_write(configured, monkeypatch, state):
    client, config, grants, votes = configured
    body = _body(http.read(client))
    assert _post(client, body).status_code == 200
    finalization._vote(client, votes[:2])
    assert finalization._finalize(client).status_code == 200
    retained, before = http.read(client), finalization._snapshot(config.database_path)
    auth = config.statement_authenticator
    if state == "removed":
        auth = None
    elif state == "revoked":
        auth.revoke(grants[0].grant_id)
    else:
        auth = ConfiguredCouncilStatementAuthenticator(grants, clock=lambda: http.NOW + timedelta(days=1))
    if auth is not None:
        monkeypatch.setattr(auth, "authorize", _forbidden)
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    reopened = http.client_for(replace(config, statement_authenticator=auth))
    assert _post(reopened, body).json() == retained
    _error(_post(reopened, _body(retained, request_id="fresh-after-close")), "SESSION_CLOSED")
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("attack,code,status", [
    ("signature", "STATEMENT_AUTHENTICATION_FAILED", 403), ("grant", "STATEMENT_GRANT_REFUSED", 403),
    ("principal", "STATEMENT_GRANT_SCOPE_MISMATCH", 403), ("revoked", "STATEMENT_GRANT_REFUSED", 403),
    ("expired", "STATEMENT_GRANT_EXPIRED", 403), ("deadline", "STATEMENT_GRANT_EXPIRED", 403),
    ("grant-seat", "STATEMENT_GRANT_SCOPE_MISMATCH", 403), ("grant-context", "STATEMENT_GRANT_SCOPE_MISMATCH", 403),
    ("grant-session", "STATEMENT_GRANT_SCOPE_MISMATCH", 403), ("unconfigured", "STATEMENT_AUTHENTICATOR_UNAVAILABLE", 503),
])
def test_fresh_statement_requires_current_scoped_possession_authentication(configured, attack, code, status):
    client, config, grants, _ = configured
    body = _body(http.read(client), **{"grant": {"grant_id": "missing"}, "principal": {"principal_id": "foreign"}}.get(attack, {}))
    if attack == "signature":
        body["signature"] = "0" * 64
    elif attack == "revoked":
        config.statement_authenticator.revoke(grants[0].grant_id)
    elif attack == "unconfigured":
        client = http.client_for(replace(config, statement_authenticator=None))
    elif attack in {"expired", "deadline"}:
        clock = grants[0].expires_at if attack == "deadline" else http.NOW + timedelta(days=1)
        client = http.client_for(replace(config, statement_authenticator=ConfiguredCouncilStatementAuthenticator(grants, clock=lambda: clock)))
    elif attack.startswith("grant-"):
        wrong = replace(grants[0], **{"grant-seat": {"seat_id": "B"}, "grant-context": {"context_digest": Digest.sha256("a" * 64)},
            "grant-session": {"session_id": "untouched-session"}}[attack])
        client = http.client_for(replace(config, statement_authenticator=ConfiguredCouncilStatementAuthenticator((wrong,), clock=lambda: http.NOW)))
    before = finalization._snapshot(config.database_path)
    _error(_post(client, body), code, status)
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("changes,code", [
    ({"context_digest": "a" * 64}, "STATEMENT_CONTEXT_MISMATCH"),
    ({"session_id": "untouched-session"}, "DECISION_SCOPE_MISMATCH"),
    ({"seat_id": "absent"}, "STATEMENT_SEAT_NOT_FOUND"),
    ({"expected_storage_revision": 99}, "SESSION_REVISION_CONFLICT"),
    ({"kind": "REPLY", "reply_to_request_id": "missing"}, "STATEMENT_REPLY_NOT_FOUND"),
    ({"kind": "REPLY", "reply_to_request_id": "statement-once"}, "STATEMENT_REPLY_NOT_FOUND"),
])
def test_semantic_source_revision_and_reply_refusals_preserve_all_rows(configured, changes, code):
    client, config, _, _ = configured
    before = finalization._snapshot(config.database_path)
    _error(_post(client, _body(http.read(client), **changes)), code)
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("changes", [{"text": "changed"}, {"signature": "0" * 64}, {"expected_storage_revision": 99}, {"kind": "OPPOSITION"}])
def test_same_request_cannot_be_rebound_even_after_authenticator_removal(configured, changes):
    client, config, _, _ = configured
    body = _body(http.read(client))
    assert _post(client, body).status_code == 200
    before = finalization._snapshot(config.database_path)
    _error(_post(http.client_for(replace(config, statement_authenticator=None)), {**body, **changes}), "STATEMENT_REQUEST_CONFLICT")
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("changes", [{"schema": "wrong"}, {"expected_storage_revision": True}, {"expected_storage_revision": "1"},
    {"kind": "VOTE"}, {"text": None}, {"text": "\ud800"}, {"signature": "A" * 64}, {"signature": "bad"}, {"authority_effect": "Execute"}])
def test_wire_refuses_coercion_unknown_fields_and_bad_encoding(configured, changes):
    client, config, _, _ = configured
    before = finalization._snapshot(config.database_path)
    _error(_post(client, {**_body(http.read(client)), **changes}), "INVALID_DECISION_REQUEST", 422)
    assert finalization._snapshot(config.database_path) == before


@pytest.mark.parametrize("changes", [{"text": " \n"}, {"text": "é" * 4097}, {"evidence_digest": None},
    {"kind": "REPLY", "reply_to_request_id": None}, {"kind": "QUESTION", "reply_to_request_id": "other"}])
def test_structurally_typed_invalid_statement_values_are_refused(configured, changes):
    client, config, _, _ = configured
    before = finalization._snapshot(config.database_path)
    _error(_post(client, _body(http.read(client), **changes)), "INVALID_COUNCIL_STATEMENT")
    assert finalization._snapshot(config.database_path) == before


def test_operator_authentication_precedes_parsing_storage_and_statement_credentials(configured, monkeypatch):
    client, config, _, _ = configured
    before = finalization._snapshot(config.database_path)
    monkeypatch.setattr(SqliteSessionStore, "get", _forbidden)
    monkeypatch.setattr(config.statement_authenticator, "authorize", _forbidden)
    _error(client.post(http.BASE + "/statements", content=b"private-malformed-body"), "OPERATOR_CREDENTIAL_REQUIRED", 401)
    assert finalization._snapshot(config.database_path) == before


def test_post_write_failure_rolls_back_and_exact_retry_can_append_once(configured, monkeypatch):
    client, config, _, _ = configured
    body, before = _body(http.read(client)), finalization._snapshot(config.database_path)
    original = SqliteSessionStore.save

    def fail_after_write(store, session):
        original(store, session)
        raise sqlite3.OperationalError("private-injected-sql-failure")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fail_after_write)
        _error(_post(client, body), "DECISION_STORAGE_UNAVAILABLE", 503)
    assert finalization._snapshot(config.database_path) == before
    assert _post(client, body).status_code == 200
    assert len(http.read(client)["statements"]["entries"]) == 1


def test_two_loaded_statement_writers_keep_the_first_cas_winner(configured):
    client, config, _, _ = configured
    first, second = (SqliteGovernanceUnitOfWork(str(config.database_path)) for _ in range(2))
    try:
        stores = [SqliteSessionStore(first), SqliteSessionStore(second)]
        sessions = [store.get(http.SID) for store in stores]
        for index, session in enumerate(sessions):
            statement = SignedCouncilStatement.from_payload(_body(http.read(client), request_id=f"writer-{index}"))
            with config.statement_authenticator.authorize(statement):
                session.record_council_statement(statement)
        with first:
            stores[0].save(sessions[0])
        winner, snapshot = http.read(client), finalization._snapshot(config.database_path)
        with pytest.raises(DomainInvariantError) as error, second:
            stores[1].save(sessions[1])
        assert error.value.code == "SESSION_REVISION_CONFLICT"
        assert http.read(client) == winner
        assert finalization._snapshot(config.database_path) == snapshot
    finally:
        first.close()
        second.close()


def test_process_local_revocation_cannot_overtake_admitted_statement_commit(configured, monkeypatch):
    client, config, grants, _ = configured
    body = _body(http.read(client))
    entered, release, revoking, revoked = Event(), Event(), Event(), Event()
    order, commit = [], SqliteGovernanceUnitOfWork.commit

    def delayed_commit(uow):
        entered.set()
        assert release.wait(5), "Commit was not released"
        commit(uow)
        order.append("committed")

    def revoke():
        revoking.set()
        config.statement_authenticator.revoke(grants[0].grant_id)
        order.append("revoked")
        revoked.set()

    monkeypatch.setattr(SqliteGovernanceUnitOfWork, "commit", delayed_commit)
    with ThreadPoolExecutor(max_workers=2) as pool:
        pending = pool.submit(_post, client, body)
        try:
            assert entered.wait(5)
            revocation = pool.submit(revoke)
            assert revoking.wait(5)
            assert not revoked.wait(0.1)
        finally:
            release.set()
        assert pending.result(timeout=10).status_code == 200
        revocation.result(timeout=10)
    assert order == ["committed", "revoked"]
    _error(_post(client, _body(http.read(client), request_id="after-revocation")), "STATEMENT_GRANT_REFUSED", 403)


@pytest.mark.parametrize("mutation", ["bool-sequence", "gap", "context", "signature", "future-revision",
    "duplicate-request", "forward-reply", "foreign-seat", "duplicate-json", "unknown-field"])
def test_canonical_stored_tampering_refuses_read_and_retry_without_any_write(configured, mutation):
    client, config, _, _ = configured
    first = _body(http.read(client))
    assert _post(client, first).status_code == 200
    second = _body(http.read(client), request_id="reply-once", kind="REPLY", reply_to_request_id=first["request_id"])
    assert _post(client, second).status_code == 200
    stored = json.loads(_stored(config))
    entry, later = stored["entries"]
    edits = {"bool-sequence": (entry, "sequence", True), "gap": (entry, "sequence", 2),
        "context": (stored, "context_digest", "f" * 64), "signature": (entry["statement"], "signature", "0" * 64),
        "future-revision": (entry["statement"], "expected_storage_revision", 999),
        "duplicate-request": (later["statement"], "request_id", first["request_id"]),
        "foreign-seat": (entry["statement"], "seat_id", "unknown-seat"), "unknown-field": (entry, "authority_effect", "Execute")}
    if mutation in edits:
        target, key, value = edits[mutation]
        target[key] = value
    if mutation == "forward-reply":
        entry["statement"].update(kind="REPLY", reply_to_request_id=second["request_id"])
    # Rehash semantic attacks so they reach chronology, revision, seat, and reply validation.
    if mutation in {"future-revision", "duplicate-request", "forward-reply", "foreign-seat"}:
        for record in stored["entries"]:
            record["statement_digest"] = hashlib.sha256(_canonical(record["statement"])).hexdigest()
    raw = _canonical(stored).decode()
    if mutation == "duplicate-json":
        raw = raw.replace('"entries":', '"entries":[],"entries":', 1)
    _write(config, raw)
    before = finalization._snapshot(config.database_path)
    _error(client.get(http.BASE + "/decision", headers=http.HEADERS), "INVALID_STORED_COUNCIL_STATEMENTS", 500)
    _error(_post(client, first), "INVALID_STORED_COUNCIL_STATEMENTS", 500)
    assert finalization._snapshot(config.database_path) == before


def test_valid_statement_ledger_cannot_be_transplanted_to_a_different_session(configured):
    client, config, _, _ = configured
    body = _body(http.read(client))
    assert _post(client, body).status_code == 200
    _write(config, _stored(config), sid="untouched-session")
    before = finalization._snapshot(config.database_path)
    _error(client.get("/api/councils/meetings/decision", params={"session_id": "untouched-session"}, headers=http.HEADERS),
           "INVALID_STORED_COUNCIL_STATEMENTS", 500)
    assert finalization._snapshot(config.database_path) == before


def test_nullable_column_migration_preserves_sessions_without_inventing_speech(configured):
    client, config, _, _ = configured
    before = http.read(client)
    rows = finalization._snapshot(config.database_path)
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("ALTER TABLE council_sessions DROP COLUMN statements_json")
        connection.commit()
    assert http.read(http.client_for(config)) == before
    assert _stored(config) is None
    assert before["statements"]["entries"] == []
    after = finalization._snapshot(config.database_path)
    for table in ("governance_events", "governance_outbox"):
        assert after[table] == rows[table]
    for original, migrated in zip(rows["council_sessions"], after["council_sessions"], strict=True):
        assert {k: v for k, v in original.items() if k != "statements_json"} == {
            k: v for k, v in migrated.items() if k != "statements_json"}


def test_exact_utf8_limit_is_retained_and_capacity_preserves_historical_retry(configured, monkeypatch):
    client, config, _, _ = configured
    view = http.read(client)
    first = _body(view, text="é" * 4096)
    assert len(first["text"].encode()) == 8192
    assert _post(client, first).status_code == 200
    # Use the same authenticated callable workflow for remaining admissions, without redundant HTTP transport.
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        workflow = CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow, authenticator=config.authenticator,
            statement_authenticator=config.statement_authenticator)
        for index in range(1, 256):
            payload = _body({**view, "storage_revision": view["storage_revision"] + index},
                request_id=f"bounded-{index}", kind="QUESTION", text="Short literal question?", evidence_digest=None)
            session = workflow.record_council_statement(http.SID, SignedCouncilStatement.from_payload(payload))
            assert session.storage_revision == view["storage_revision"] + index + 1
    finally:
        uow.close()
    retained = http.read(http.client_for(config))
    assert len(retained["statements"]["entries"]) == 256
    assert retained["statements"]["entries"][0]["statement"] == first
    before = finalization._snapshot(config.database_path)
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    monkeypatch.setattr(config.statement_authenticator, "authorize", _forbidden)
    _error(_post(client, _body(retained, request_id="over-capacity")), "STATEMENT_LIMIT")
    assert _post(client, first).json() == retained
    assert finalization._snapshot(config.database_path) == before
