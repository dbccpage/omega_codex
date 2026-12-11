"""Keyed terminal results survive uncertain responses. AuthorityEffect: None."""

import hashlib
import json
import sqlite3
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from datetime import timedelta
from fractions import Fraction
from threading import Barrier, Lock

import pytest

from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilSeat,
    DecisionContext,
)
from omega_engine_governance.domain.council_deliberation.finalization_request import (
    FinalizationRequest,
)
from omega_engine_governance.domain.council_deliberation.resolution_decree import ResolutionDecree
from omega_engine_governance.domain.council_deliberation.services.blackrod_active_interceptor import (
    BlackrodActiveInterceptor,
)
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.frontend.api.council_decisions import DecisionApiConfig
from omega_engine_governance.infrastructure.council_deliberation.configured_vote_authenticator import (
    ConfiguredVoteAuthenticator,
    SeatGrant,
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
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)

KEY = "finalize-1"
# Deliberately unhedged input exercises the real claim-discipline veto.
VETO_MOTION = "This result is flawless."


def _host(path, text=http.MOTION, *, sid=http.SID, revision=1):
    context = DecisionContext(
        council_id="LogosTechne", roster_revision="roster-1",
        seats=(CouncilSeat("A", Fraction(1)), CouncilSeat("B", Fraction(1))),
        motion_id="motion-1", motion_revision=revision, motion_digest=http.digest(text),
        evidence_digest=http.digest("evidence"), contract_digest=http.digest("contract"),
        policy_id="standard-proposal-v1",
    )
    grants = tuple(
        SeatGrant(f"grant-{seat}", f"principal-{seat}", seat, sid, context.digest,
                  http.NOW + timedelta(hours=1), hashlib.sha256(f"test-{seat}".encode()).digest())
        for seat in ("A", "B")
    )
    auth = ConfiguredVoteAuthenticator(grants, clock=lambda: http.NOW)
    uow = SqliteGovernanceUnitOfWork(str(path))
    try:
        CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow, authenticator=auth).convene_session(
            context.council_id, "Terminal retry controls", sid, context=context, motion_text=text,
        )
    finally:
        uow.close()
    config = DecisionApiConfig(path, http.TOKEN, auth)
    return http.client_for(config), config, grants


@pytest.fixture
def configured(tmp_path):
    return _host(tmp_path / "decisions.sqlite")


def _vote(client, grants):
    response = client.post(http.BASE + "/votes", headers=http.HEADERS,
                           json={"ballots": [http.ballot(grant) for grant in grants]})
    assert response.status_code == 200, response.text


def _finalize(client, text=http.MOTION, key=KEY, *, sid=http.SID):
    command = {"motion_text": text}
    if key is not None:
        command["request_id"] = key
    return client.post(f"/api/councils/meetings/{sid}/decision", headers=http.HEADERS, json=command)


def _snapshot(path):
    with sqlite3.connect(path) as connection:
        connection.row_factory = sqlite3.Row
        return {
            table: [dict(row) for row in connection.execute(f"SELECT * FROM {table} ORDER BY rowid")]
            for table in ("council_sessions", "governance_events", "governance_outbox")
        }


def _metadata(path, sid=http.SID):
    with sqlite3.connect(path) as connection:
        return connection.execute(
            "SELECT finalization_request_json FROM council_sessions WHERE session_id = ?", (sid,),
        ).fetchone()[0]


def _forbidden(*args, **kwargs):
    pytest.fail("A terminal replay reauthenticated, audited, or saved")


@pytest.mark.parametrize("text,status", [(http.MOTION, 200), (VETO_MOTION, 409)])
def test_keyed_terminal_reopens_without_reauthentication_audit_or_write(tmp_path, monkeypatch,
                                                                     text, status):
    client, config, grants = _host(tmp_path / "terminal.sqlite", text)
    _vote(client, grants)
    first = _finalize(client, text)
    assert first.status_code == status, first.text
    terminal = http.read(client)
    assert terminal["status"] == ("RESOLVED" if status == 200 else "VETOED")
    if status == 409:
        assert first.json() == {"detail": {"code": "BLACKROD_VETO"}}
        with sqlite3.connect(config.database_path) as connection:
            reason = connection.execute("SELECT blackrod_veto_reason FROM council_sessions").fetchone()[0]
        assert reason.startswith("CLAIM_DISCIPLINE_BREACH:")
    assert terminal["authority_effect"] == "None"
    # Independent digest oracle includes command version, context, session, key, and exact motion.
    command = {"schema": "oegov-finalization-command-v1", "request_id": KEY,
               "session_id": http.SID, "context_digest": terminal["context_digest"],
               "motion_digest": hashlib.sha256(text.encode()).hexdigest()}
    raw = json.dumps(command, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()
    assert json.loads(_metadata(config.database_path)) == {
        "schema": "oegov-finalization-request-v1", "request_id": KEY,
        "command_digest": hashlib.sha256(raw).hexdigest(),
    }
    before = _snapshot(config.database_path)
    restarted_auth = ConfiguredVoteAuthenticator(grants, clock=lambda: http.NOW)
    monkeypatch.setattr(restarted_auth, "verify", _forbidden)
    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", _forbidden)
    monkeypatch.setattr(SqliteSessionStore, "save", _forbidden)
    restarted = http.client_for(replace(config, authenticator=restarted_auth))
    retry = _finalize(restarted, text)
    assert retry.status_code == status, retry.text
    assert retry.json() == first.json()
    assert http.read(restarted) == terminal
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("revoked", [False, True], ids=["expired", "revoked"])
def test_replay_is_historical_while_verification_requires_current_grants(configured, revoked):
    client, config, grants = configured
    _vote(client, grants)
    first = _finalize(client)
    assert first.status_code == 200
    clock = (lambda: http.NOW) if revoked else (lambda: http.NOW + timedelta(hours=2))
    auth = ConfiguredVoteAuthenticator(grants, clock=clock)
    if revoked:
        auth.revoke(grants[0].grant_id)
    restarted = http.client_for(replace(config, authenticator=auth))
    before = _snapshot(config.database_path)
    retry = _finalize(restarted)
    assert retry.status_code == 200
    assert retry.json() == first.json()
    verification = restarted.post(http.BASE + "/verification", headers=http.HEADERS,
                                  json={"context_digest": first.json()["context_digest"]})
    assert verification.status_code == 403
    assert verification.json() == {"detail": {"code": (
        "VOTE_GRANT_REFUSED" if revoked else "VOTE_GRANT_EXPIRED"
    )}}
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("text", [http.MOTION, VETO_MOTION])
def test_terminal_conflicts_cannot_rebind_key_or_exact_motion(tmp_path, text):
    client, config, grants = _host(tmp_path / "conflict.sqlite", text)
    _vote(client, grants)
    assert _finalize(client, text).status_code in (200, 409)
    before = _snapshot(config.database_path)
    for incoming_text, key, code in (
        (text + " ", KEY, "FINALIZATION_REQUEST_CONFLICT"),
        (text, "different-key", "SESSION_CLOSED"),
        (text, None, "SESSION_CLOSED"),
    ):
        response = _finalize(http.client_for(config), incoming_text, key)
        assert response.status_code == 409
        assert response.json() == {"detail": {"code": code}}
        assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("text", [http.MOTION, VETO_MOTION])
def test_unkeyed_terminal_cannot_be_claimed_by_new_key(tmp_path, text):
    client, config, grants = _host(tmp_path / "unkeyed.sqlite", text)
    _vote(client, grants)
    assert _finalize(client, text, None).status_code in (200, 409)
    assert _metadata(config.database_path) is None
    before = _snapshot(config.database_path)
    for key in (None, KEY):
        response = _finalize(http.client_for(config), text, key)
        assert response.status_code == 409
        assert response.json() == {"detail": {"code": "SESSION_CLOSED"}}
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("status", [SessionStatus.RESOLVED, SessionStatus.VETOED])
def test_context_free_legacy_terminal_keeps_session_closed(configured, status):
    _, config, _ = configured
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        workflow = CouncilDeliberationWorkflow(store, uow)
        session = workflow.convene_session("LogosTechne", "Historical", "legacy-terminal")
        session.status = status
        if status is SessionStatus.RESOLVED:
            session.decree = ResolutionDecree("LogosTechne", "Historical motion", http.digest("legacy"))
        else:
            session.blackrod_veto_reason = "Historical veto"
        with uow:
            store.save(session)
    finally:
        uow.close()
    before = _snapshot(config.database_path)
    for key in (None, KEY):
        response = _finalize(http.client_for(config), key=key, sid="legacy-terminal")
        assert response.status_code == 409
        assert response.json() == {"detail": {"code": "SESSION_CLOSED"}}
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("refusal", ["motion", "quorum", "grant"])
def test_refused_first_attempt_does_not_consume_key(configured, refusal):
    client, config, grants = configured
    if refusal != "quorum":
        _vote(client, grants)
    failing_client = client
    if refusal == "grant":
        auth = ConfiguredVoteAuthenticator(grants, clock=lambda: http.NOW)
        auth.revoke(grants[0].grant_id)
        failing_client = http.client_for(replace(config, authenticator=auth))
    before = _snapshot(config.database_path)
    response = _finalize(failing_client, http.MOTION + " " if refusal == "motion" else http.MOTION)
    code = {"motion": "MOTION_CONTENT_MISMATCH", "quorum": "DECREE_NOT_PASSED",
            "grant": "VOTE_GRANT_REFUSED"}[refusal]
    assert response.status_code == (403 if refusal == "grant" else 409)
    assert response.json() == {"detail": {"code": code}}
    assert _metadata(config.database_path) is None
    assert _snapshot(config.database_path) == before
    if refusal == "quorum":
        _vote(client, grants)
    assert _finalize(client).status_code == 200
    assert json.loads(_metadata(config.database_path))["request_id"] == KEY


@pytest.mark.parametrize("text,status", [(http.MOTION, 200), (VETO_MOTION, 409)])
def test_save_failure_rolls_back_terminal_and_request_metadata(tmp_path, monkeypatch, text, status):
    client, config, grants = _host(tmp_path / "rollback.sqlite", text)
    _vote(client, grants)
    before = _snapshot(config.database_path)
    original = SqliteSessionStore.save

    def save_then_fail(self, session):
        original(self, session)
        raise sqlite3.OperationalError("injected after SQL write")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", save_then_fail)
        response = _finalize(client, text)
    assert response.status_code == 503
    assert response.json() == {"detail": {"code": "DECISION_STORAGE_UNAVAILABLE"}}
    assert _snapshot(config.database_path) == before
    assert _metadata(config.database_path) is None
    assert _finalize(http.client_for(config), text).status_code == status
    assert _metadata(config.database_path) is not None


@pytest.mark.parametrize("mutation", ["json", "null", "list", "duplicate", "schema", "extra", "id",
                                      "digest_type", "digest_value", "digest_uppercase",
                                      "digest_whitespace", "digest_binding"])
def test_malformed_persisted_metadata_refuses_without_writes(configured, mutation):
    client, config, grants = configured
    _vote(client, grants)
    assert _finalize(client).status_code == 200
    record = json.loads(_metadata(config.database_path))
    if mutation in ("json", "null", "list"):
        raw = {"json": "{private-corrupt-value", "null": "null", "list": "[]"}[mutation]
    elif mutation == "duplicate":
        raw = json.dumps(record)[:-1] + ', "request_id": "finalize-1"}'
    else:
        field, value = {
            "schema": ("schema", "future-version"), "extra": ("unexpected", "private-corrupt-value"),
            "id": ("request_id", 12), "digest_type": ("command_digest", []),
            "digest_value": ("command_digest", "invalid"),
            "digest_uppercase": ("command_digest", record["command_digest"].upper()),
            "digest_whitespace": ("command_digest", " " + record["command_digest"]),
            "digest_binding": ("command_digest", "0" * 64),
        }[mutation]
        record[field] = value
        raw = json.dumps(record)
    with sqlite3.connect(config.database_path) as connection:
        connection.execute("UPDATE council_sessions SET finalization_request_json = ?", (raw,))
    before = _snapshot(config.database_path)
    restarted = http.client_for(config)
    for response in (restarted.get(http.BASE + "/decision", headers=http.HEADERS), _finalize(restarted)):
        assert response.status_code == 500
        assert response.json() == {"detail": {"code": "INVALID_STORED_FINALIZATION_REQUEST"}}
        assert "private-corrupt-value" not in response.text
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("scope", ["session", "context", "motion"])
def test_valid_metadata_cannot_be_transplanted_between_scopes(tmp_path, scope):
    source, source_config, source_grants = _host(tmp_path / "source.sqlite")
    _vote(source, source_grants)
    assert _finalize(source).status_code == 200
    sid = "other-session" if scope == "session" else http.SID
    text = http.MOTION + " Changed motion." if scope == "motion" else http.MOTION
    target, config, grants = _host(tmp_path / "target.sqlite", text, sid=sid,
                                  revision=2 if scope == "context" else 1)
    response = target.post(f"/api/councils/meetings/{sid}/votes", headers=http.HEADERS,
                           json={"ballots": [http.ballot(grant) for grant in grants]})
    assert response.status_code == 200
    assert _finalize(target, text, sid=sid).status_code == 200
    with sqlite3.connect(config.database_path) as connection:
        connection.execute("UPDATE council_sessions SET finalization_request_json = ?",
                           (_metadata(source_config.database_path),))
    before = _snapshot(config.database_path)
    response = _finalize(http.client_for(config), text, sid=sid)
    assert response.status_code == 500
    assert response.json() == {"detail": {"code": "INVALID_STORED_FINALIZATION_REQUEST"}}
    assert _snapshot(config.database_path) == before


def test_legacy_column_migration_does_not_retroactively_claim_terminal(configured):
    client, config, grants = configured
    _vote(client, grants)
    first = _finalize(client, key=None)
    assert first.status_code == 200
    before = _snapshot(config.database_path)
    with sqlite3.connect(config.database_path) as connection:
        connection.execute("ALTER TABLE council_sessions DROP COLUMN finalization_request_json")
    restarted = http.client_for(config)
    assert http.read(restarted) == first.json()
    assert _metadata(config.database_path) is None
    response = _finalize(restarted)
    assert response.status_code == 409
    assert response.json() == {"detail": {"code": "SESSION_CLOSED"}}
    assert _snapshot(config.database_path) == before


def test_two_connections_same_key_share_one_terminal_audit(configured, monkeypatch):
    client, config, grants = configured
    _vote(client, grants)
    before = _snapshot(config.database_path)
    barrier, initialization, audit_lock = Barrier(2), Lock(), Lock()
    audit_calls = []
    original = BlackrodActiveInterceptor.audit_session_for_ratification

    def counted_audit(self, session, proposed_decree_text):
        with audit_lock:
            audit_calls.append(session.id.value)
        return original(self, session, proposed_decree_text)

    monkeypatch.setattr(BlackrodActiveInterceptor, "audit_session_for_ratification", counted_audit)

    def finalize():
        uow = SqliteGovernanceUnitOfWork(str(config.database_path))
        try:
            # This test targets command serialization, not inherited schema installation races.
            with initialization:
                uow.connection
            barrier.wait(timeout=5)
            workflow = CouncilDeliberationWorkflow(SqliteSessionStore(uow), uow,
                                                   authenticator=config.authenticator)
            return workflow.ratify_decree(http.SID, http.MOTION, request_id=KEY)
        finally:
            uow.close()

    with ThreadPoolExecutor(max_workers=2) as pool:
        futures = [pool.submit(finalize) for _ in range(2)]
        results = [future.result(timeout=15) for future in futures]
    assert all(session.status is SessionStatus.RESOLVED for session in results)
    assert results[0].decree.id == results[1].decree.id
    assert results[0].finalization_request == results[1].finalization_request
    assert audit_calls == [http.SID]
    after = _snapshot(config.database_path)
    assert after["governance_events"] == before["governance_events"]
    assert after["governance_outbox"] == before["governance_outbox"]
    assert len(after["council_sessions"]) == 1
    assert _finalize(http.client_for(config)).status_code == 200
    assert _snapshot(config.database_path) == after


def test_invalid_metadata_is_rejected_on_sqlite_save_and_in_memory_replay(configured):
    client, config, grants = configured
    _vote(client, grants)
    assert _finalize(client).status_code == 200
    before = _snapshot(config.database_path)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        sql_store = SqliteSessionStore(uow)
        session = sql_store.get(http.SID)
        session.finalization_request = FinalizationRequest(KEY, http.digest("wrong binding"))
        with pytest.raises(DomainInvariantError, match="INVALID_FINALIZATION_REQUEST"):
            with uow:
                sql_store.save(session)
        memory = InMemorySessionStore()
        session.storage_revision = 0
        memory.save(session)
        workflow = CouncilDeliberationWorkflow(memory, uow, authenticator=config.authenticator)
        with pytest.raises(DomainInvariantError, match="INVALID_FINALIZATION_REQUEST"):
            workflow.ratify_decree(http.SID, http.MOTION, request_id=KEY)
        assert memory.get(http.SID).finalization_request == session.finalization_request
    finally:
        uow.close()
    assert _snapshot(config.database_path) == before


@pytest.mark.parametrize("text", [http.MOTION, VETO_MOTION])
def test_keyed_in_memory_replay_rejects_raw_string_status(tmp_path, text):
    client, config, grants = _host(tmp_path / "string-status.sqlite", text)
    _vote(client, grants)
    assert _finalize(client, text).status_code in (200, 409)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        session = SqliteSessionStore(uow).get(http.SID)
        session.status = session.status.value
        memory = InMemorySessionStore()
        session.storage_revision = 0
        memory.save(session)
        workflow = CouncilDeliberationWorkflow(memory, uow, authenticator=config.authenticator)
        with pytest.raises(DomainInvariantError, match="INVALID_FINALIZATION_REQUEST"):
            workflow.ratify_decree(http.SID, text, request_id=KEY)
        assert type(memory.get(http.SID).status) is str
    finally:
        uow.close()


@pytest.mark.parametrize("mutation", ["resolved_with_reason", "not_terminal", "veto_without_reason",
                                      "missing_context"])
def test_metadata_requires_coherent_terminal_state(configured, mutation):
    client, config, grants = configured
    _vote(client, grants)
    assert _finalize(client).status_code == 200
    with sqlite3.connect(config.database_path) as connection:
        assignments = {
            "resolved_with_reason": "blackrod_veto_reason = 'contradictory veto'",
            "not_terminal": "status = 'DELIBERATING', decree_json = NULL",
            "veto_without_reason": "status = 'VETOED', decree_json = NULL, blackrod_veto_reason = NULL",
            "missing_context": "decision_json = NULL, observations_json = NULL, attendance_json = NULL, motion_text = NULL",
        }
        connection.execute("UPDATE council_sessions SET " + assignments[mutation])
    before = _snapshot(config.database_path)
    restarted = http.client_for(config)
    for response in (restarted.get(http.BASE + "/decision", headers=http.HEADERS), _finalize(restarted)):
        assert response.status_code == 500
        assert response.json() == {"detail": {"code": "INVALID_STORED_FINALIZATION_REQUEST"}}
    assert _snapshot(config.database_path) == before
