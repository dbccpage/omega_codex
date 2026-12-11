"""Voted follow-up motions create fresh council sessions atomically with source review history."""

import hashlib
import json
import sqlite3
from contextlib import closing
from copy import deepcopy
from dataclasses import asdict, replace
from datetime import timedelta
from fractions import Fraction

import pytest

from omega_engine_governance.domain.council_deliberation.council_profile import CouncilProfile
from omega_engine_governance.domain.council_deliberation.decision import CouncilSeat
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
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
from omega_engine_governance.tests.integration import test_council_action_attempts as attempts
from omega_engine_governance.tests.integration import test_council_action_proposals as actions
from omega_engine_governance.tests.integration import test_council_action_reviews as reviews
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.tests.integration import (
    test_council_finalization_retries as finalization,
)

halt_host = reviews.halt_host
case = reviews.case
CHILD = "follow-up/../child"


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _hash(value):
    return hashlib.sha256(_canonical(value).encode()).hexdigest()


def _prepare(case, *, review_sid="independent-review", profile_changes=None, **changes):
    source = case.captured
    profile = CouncilProfile("follow-up-profile", source["context"]["council_id"], "new-roster",
        (CouncilSeat("fresh-seat", Fraction(1)),), Digest.sha256(source["context"]["contract_digest"]))
    if profile_changes:
        profile = replace(profile, **profile_changes)
    spec = {"child_session_id": CHILD, "profile_id": profile.profile_id,
        "profile_digest": profile.digest.value, "topic": "Explicit follow-up topic λ",
        "motion_id": "new-motion", "motion_revision": 1, "motion_text": "Consider the next bounded step.\r\nExact new text λ",
        "evidence_digest": "9" * 64, **changes}
    prior = source["action_reviews"]["entries"]
    motion = {**reviews._motion(source, disposition="FOLLOW_UP", previous=prior[-1]["record_digest"] if prior else None),
              "schema": "oegov-action-review-motion-v2", "follow_up": spec}
    review, review_config = reviews._review(case, motion=motion, sid=review_sid)
    body = {**reviews._body(case, review), "follow_up": spec}
    config = replace(case.config, profiles=(profile,))
    return body, review, profile, config, review_config


def _read(client, sid):
    result = client.get(reviews.PREFIX + "/decision", params={"session_id": sid}, headers=http.HEADERS)
    assert result.status_code == 200, result.text
    return result.json()


def _row(case, sid):
    return next(row for row in finalization._snapshot(case.host.governance_path)["council_sessions"] if row["session_id"] == sid)


def _change(case, sid, column, value):
    with closing(sqlite3.connect(case.host.governance_path)) as connection:
        connection.execute(f"UPDATE council_sessions SET {column}=? WHERE session_id=?", (value, sid))
        connection.commit()


def _accept(case, body, config, *, query=False):
    result = reviews._post(case, body, client=http.client_for(config), query=query)
    assert result.status_code == 200, result.text
    return result.json()


def _expected_context(body, source):
    spec = body["follow_up"]
    return {"council_id": source["context"]["council_id"], "roster_revision": "new-roster",
        "seats": [{"seat_id": "fresh-seat", "weight": [1, 1], "role": "VOTER", "recused": False}],
        "motion_id": spec["motion_id"], "motion_revision": 1,
        "motion_digest": hashlib.sha256(spec["motion_text"].encode()).hexdigest(),
        "evidence_digest": spec["evidence_digest"], "contract_digest": source["context"]["contract_digest"],
        "policy_id": "standard-proposal-v1"}


def _context_digest(context):
    return _hash({"context": context, "policy": {"id": "standard-proposal-v1",
        "quorum": "2 * participating_weight > seated_voting_weight", "approval": "2 * aye_weight > participating_weight",
        "abstentions": "participate without affirmative weight", "recusals": "cannot vote; retain seated voting weight",
        "authority_effect": "None"}})


def _expected_record(body, review, context, sequence=1):
    record = {"sequence": sequence, "request_id": body["request_id"], "expected_storage_revision": body["expected_storage_revision"],
        "command": {key: body[key] for key in (*reviews.COMMAND_FIELDS, "follow_up")},
        "command_digest": _hash({"schema": "oegov-action-review-command-v2", "session_id": http.SID, **body}),
        "review_snapshot": reviews._snapshot_oracle(review), "child_context": context}
    return {**record, "record_digest": _hash({"schema": "oegov-action-review-record-v2", "session_id": http.SID,
                                              "context_digest": body["context_digest"], **record})}


def _expected_link(source, body, record, child_context):
    link = {"source_session_id": source["session_id"], "source_context_digest": source["context_digest"],
        "source_receipt_digest": source["decree"]["receipt_digest"], "action_id": body["action_id"],
        "review_request_id": body["request_id"], "review_record_digest": record["record_digest"],
        "review_session_id": body["review_session_id"], "review_context_digest": body["review_context_digest"],
        "review_receipt_digest": body["review_receipt_digest"], "child_context_digest": _context_digest(child_context),
        "follow_up": body["follow_up"]}
    return {**link, "link_digest": _hash({"schema": "oegov-action-follow-up-link-v1", **link})}


@pytest.mark.parametrize("query", [False, True], ids=["path", "query"])
def test_voted_follow_up_creates_fresh_child_and_retains_source_review(case, monkeypatch, query):
    body, review, _, config, review_config = _prepare(case)
    before, effects = finalization._snapshot(case.host.governance_path), attempts._snapshot(case)[1:]
    for auth in (config.authenticator, review_config.authenticator):
        monkeypatch.setattr(auth, "verify", reviews._forbidden)
    monkeypatch.setattr(case.config.owner_response_authenticator, "authorize", reviews._forbidden)
    monkeypatch.setattr(case.host.control, "cancel", reviews._forbidden)
    monkeypatch.setattr(case.host.incidents, "get", reviews._forbidden)
    monkeypatch.setattr(case.readback, "read", reviews._forbidden)
    source = _accept(case, body, config, query=query)
    child = _read(http.client_for(config), CHILD)
    context = _expected_context(body, case.captured)
    record = _expected_record(body, review, context)
    assert source["action_reviews"] == {"provenance": "RETAINED_COUNCIL_DECISION", "authority_effect": "None", "entries": [record]}
    assert source["action_proposals"]["entries"] == [{**case.captured["action_proposals"]["entries"][0],
        "review": "FOLLOW_UP_RAISED", "review_record_digest": record["record_digest"]}]
    assert source["storage_revision"] == case.captured["storage_revision"] + 1
    assert source["session_id"] == http.SID and source["action_follow_up_link"] is None
    assert json.loads(_row(case, http.SID)["action_reviews_json"]) == {"schema": "oegov-action-reviews-v2",
        "session_id": http.SID, "context_digest": source["context_digest"], "entries": [record]}
    assert child["context"] == context and child["context_digest"] == _context_digest(context)
    assert child["topic"] == body["follow_up"]["topic"]
    assert child["motion_text"] == body["follow_up"]["motion_text"] != review["motion_text"]
    assert child["status"] == "CONVENED" and child["storage_revision"] == 1 and child["outcome"] == "NO_QUORUM"
    link = _expected_link(case.captured, body, record, context)
    assert child["action_follow_up_link"] == link and child["resumption_link"] is None
    assert json.loads(_row(case, CHILD)["action_follow_up_json"]) == {"schema": "oegov-action-follow-up-v1",
        "session_id": CHILD, "context_digest": child["context_digest"], "link": link}
    assert child["ballots"] == [] and child["fixture_observations"] == []
    assert all(not records for records in child["observations"].values())
    assert child["observation_history"]["entries"] == child["attendance"]["entries"] == []
    assert all(subject["presence"] == "UNKNOWN" for subject in child["attendance"]["current"])
    assert all(child[key]["entries"] == [] for key in ("action_proposals", "action_attempts", "action_reviews"))
    assert child["decree"] is child["rejection"] is child["no_quorum_close"] is None
    assert child["authority_effect"] == "None"
    after = finalization._snapshot(case.host.governance_path)
    assert after["governance_events"] == before["governance_events"] and after["governance_outbox"] == before["governance_outbox"]
    for old in before["council_sessions"]:
        new = next(row for row in after["council_sessions"] if row["session_id"] == old["session_id"])
        ignored = {"action_reviews_json", "storage_revision", "updated_at"} if old["session_id"] == http.SID else set()
        assert {k: v for k, v in new.items() if k not in ignored} == {k: v for k, v in old.items() if k not in ignored}
    assert attempts._snapshot(case)[1:] == effects
    assert _read(http.client_for(config), http.SID) == source and _read(http.client_for(config), CHILD) == child


def test_child_requires_new_scoped_grants_and_link_remains_outside_its_decision_receipt(case):
    body, _, _, config, _ = _prepare(case)
    _accept(case, body, config)
    child = _read(http.client_for(config), CHILD)
    grant = SeatGrant("child-grant", "new-principal", "fresh-seat", CHILD, Digest.sha256(child["context_digest"]),
                      http.NOW + timedelta(hours=1), b"new-child-test-only-signing-key-long")
    ballot = http.ballot(grant)
    before = attempts._snapshot(case)
    route = reviews.PREFIX + "/votes"
    refused = http.client_for(config).post(route, params={"session_id": CHILD}, headers=http.HEADERS, json={"ballots": [ballot]})
    actions._error(refused, "VOTE_GRANT_REFUSED", 403)
    assert attempts._snapshot(case) == before
    client = http.client_for(replace(config, authenticator=ConfiguredVoteAuthenticator((grant,), clock=lambda: http.NOW)))
    assert client.post(route, params={"session_id": CHILD}, headers=http.HEADERS, json={"ballots": [ballot]}).status_code == 200
    result = client.post(reviews.PREFIX + "/decision", params={"session_id": CHILD}, headers=http.HEADERS,
                        json={"motion_text": child["motion_text"], "request_id": "finalize-child"})
    assert result.status_code == 200, result.text
    assert result.json()["decree"]["receipt_digest"] == _hash({"schema": "oegov-standard-decision-v1", "session_id": CHILD,
        "context_digest": child["context_digest"], "ballots": [{"scheme": "oegov-ballot-hmac-sha256-v1", **ballot}],
        "outcome": "SUPPORTED_PROPOSAL", "authority_effect": "None"})
    assert result.json()["action_follow_up_link"] == child["action_follow_up_link"]


def test_exact_replay_returns_advanced_source_and_accepts_advanced_child_without_catalog_or_review(case, monkeypatch):
    body, review, _, config, _ = _prepare(case)
    source = _accept(case, body, config)
    child = _read(http.client_for(config), CHILD)
    closed = http.client_for(config).post(reviews.PREFIX + "/no-quorum", params={"session_id": CHILD}, headers=http.HEADERS,
        json={"context_digest": child["context_digest"], "motion_text": child["motion_text"], "request_id": "close-child"})
    assert closed.status_code == 200, closed.text
    later = actions._post(case.client, actions._body(source, request_id="unrelated-proposal", action_id="other-action"))
    assert later.status_code == 200, later.text
    with closing(sqlite3.connect(case.host.governance_path)) as connection:
        connection.execute("DELETE FROM council_sessions WHERE session_id=?", (review["session_id"],))
        connection.commit()
    empty = ConfiguredVoteAuthenticator((), clock=lambda: http.NOW)
    monkeypatch.setattr(empty, "verify", reviews._forbidden)
    replay_config = replace(config, profiles=(), authenticator=empty, owner_response_authenticator=None,
                            action_attempt_reader=None, action_attempt_readback=None)
    get, loaded = SqliteSessionStore.get, []

    def retained_only(store, sid):
        assert sid in {http.SID, CHILD}
        loaded.append(sid)
        return get(store, sid)

    monkeypatch.setattr(SqliteSessionStore, "get", retained_only)
    monkeypatch.setattr(SqliteSessionStore, "save", reviews._forbidden)
    before = attempts._snapshot(case)
    assert _accept(case, body, replay_config, query=True) == later.json()
    assert CHILD in loaded and http.SID in loaded
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("which", ["child", "source"])
def test_missing_required_pair_is_not_recreated_on_retry(case, which):
    body, _, _, config, _ = _prepare(case)
    _accept(case, body, config)
    with closing(sqlite3.connect(case.host.governance_path)) as connection:
        connection.execute("DELETE FROM council_sessions WHERE session_id=?", (CHILD if which == "child" else http.SID,))
        connection.commit()
    before = attempts._snapshot(case)
    response = reviews._post(case, body, client=http.client_for(replace(config, profiles=())))
    actions._error(response, "ACTION_FOLLOW_UP_CHILD_UNAVAILABLE" if which == "child" else "SESSION_NOT_FOUND",
                   409 if which == "child" else 404)
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("field,value,code", [("child_session_id", "another-child", "ACTION_REVIEW_MOTION_MISMATCH"),
    ("profile_id", "other-profile", "COUNCIL_PROFILE_NOT_FOUND"), ("profile_digest", "8" * 64, "COUNCIL_PROFILE_CHANGED"),
    ("topic", "Changed topic", "ACTION_REVIEW_MOTION_MISMATCH"), ("motion_id", "changed-motion", "ACTION_REVIEW_MOTION_MISMATCH"),
    ("motion_text", "Unvoted replacement motion", "ACTION_REVIEW_MOTION_MISMATCH"), ("evidence_digest", "8" * 64, "ACTION_REVIEW_MOTION_MISMATCH")])
def test_every_voted_child_spec_field_is_bound_before_any_child_creation(case, field, value, code):
    body, _, _, config, _ = _prepare(case)
    body = {**body, "follow_up": {**body["follow_up"], field: value}}
    before = attempts._snapshot(case)
    actions._error(reviews._post(case, body, client=http.client_for(config)), code)
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("mutation", ["missing", "changed"])
def test_fresh_child_requires_the_exact_admitted_host_profile(case, mutation):
    body, _, profile, config, _ = _prepare(case)
    if mutation == "missing":
        config = replace(config, profiles=())
        code = "COUNCIL_PROFILE_NOT_FOUND"
    else:
        profile = replace(profile, roster_revision="changed")
        config = replace(config, profiles=(profile,))
        code = "COUNCIL_PROFILE_CHANGED"
    before = attempts._snapshot(case)
    actions._error(reviews._post(case, body, client=http.client_for(config)), code)
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("changes", [{"council_id": "OtherCouncil"}, {"contract_digest": Digest.sha256("8" * 64)}])
def test_authentically_voted_and_current_profile_must_stay_in_source_council_contract(case, changes):
    body, _, _, config, _ = _prepare(case, profile_changes=changes)
    before = attempts._snapshot(case)
    actions._error(reviews._post(case, body, client=http.client_for(config)), "ACTION_FOLLOW_UP_CONTEXT_MISMATCH")
    assert attempts._snapshot(case) == before


def test_stale_source_revision_preserves_committed_winner_without_orphan_child(case):
    body, _, _, config, _ = _prepare(case)
    winner = actions._post(case.client, actions._body(case.captured, request_id="winner", action_id="other-action"))
    assert winner.status_code == 200
    before = attempts._snapshot(case)
    actions._error(reviews._post(case, body, client=http.client_for(config)), "SESSION_REVISION_CONFLICT")
    assert attempts._snapshot(case) == before


def test_existing_ordinary_child_cannot_be_replaced_or_partially_annotate_source(case):
    body, _, _, config, _ = _prepare(case)
    spec = body["follow_up"]
    creation = {key: value for key, value in spec.items() if key != "child_session_id"}
    creation["session_id"] = CHILD
    created = http.client_for(config).post(reviews.PREFIX + "/configured", headers=http.HEADERS, json=creation)
    assert created.status_code == 201, created.text
    before = attempts._snapshot(case)
    actions._error(reviews._post(case, body, client=http.client_for(config)), "SESSION_ALREADY_EXISTS")
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("stage", ["second-save", "commit"])
def test_two_actual_writes_roll_back_together_and_exact_retry_starts_child_at_one(case, monkeypatch, stage):
    body, _, _, config, _ = _prepare(case)
    before, save = attempts._snapshot(case), SqliteSessionStore.save
    saved = []

    def fault_after_write(store, session):
        revision = save(store, session)
        saved.append(session.id.value)
        if stage == "second-save" and len(saved) == 2:
            raise sqlite3.OperationalError("private atomic child write fault")
        return revision

    def fail_commit(uow):
        assert uow.connection.execute("SELECT COUNT(*) FROM council_sessions WHERE session_id=?", (CHILD,)).fetchone()[0] == 1
        raise sqlite3.OperationalError("private atomic commit fault")

    with monkeypatch.context() as patch:
        patch.setattr(SqliteSessionStore, "save", fault_after_write)
        if stage == "commit":
            patch.setattr(SqliteGovernanceUnitOfWork, "commit", fail_commit)
        response = reviews._post(case, body, client=http.client_for(config))
        actions._error(response, "DECISION_STORAGE_UNAVAILABLE", 503)
        assert "private" not in response.text
    assert saved == [http.SID, CHILD]
    assert attempts._snapshot(case) == before
    assert _accept(case, body, config)["storage_revision"] == case.captured["storage_revision"] + 1
    assert _read(http.client_for(config), CHILD)["storage_revision"] == 1


def test_legacy_defer_bytes_survive_follow_up_and_action_remains_open_for_later_capture(case):
    motion = reviews._motion(case.captured, disposition="DEFER")
    old_review, _ = reviews._review(case, sid="old-defer", motion=motion)
    old_body = reviews._body(case, old_review)
    deferred = reviews._post(case, old_body)
    assert deferred.status_code == 200, deferred.text
    old = json.loads(reviews._stored(case))["entries"][0]
    case.captured = deferred.json()
    body, _, _, config, _ = _prepare(case)
    body["request_id"] = "follow-up-after-defer"
    source = _accept(case, body, config)
    assert json.loads(reviews._stored(case))["entries"][0] == old
    assert _canonical(source["action_reviews"]["entries"][0]) == _canonical(old)
    later = attempts._post(case, attempts._body(case, source, request_id="later-capture"))
    assert later.status_code == 200, later.text
    assert reviews._post(case, old_body).json() == later.json()


@pytest.mark.parametrize("change,status,code", [({"motion_revision": True}, 422, "INVALID_DECISION_REQUEST"),
    ({"motion_revision": 2}, 422, "INVALID_DECISION_REQUEST"), ({"extra": "unvoted"}, 422, "INVALID_DECISION_REQUEST"),
    ({"child_session_id": "bad?query"}, 409, "INVALID_ACTION_FOLLOW_UP_SPEC")])
def test_strict_child_spec_wire_refuses_coercion_unknown_fields_and_wrong_revision(case, change, status, code):
    body, _, _, config, _ = _prepare(case)
    before = attempts._snapshot(case)
    body["follow_up"].update(change)
    actions._error(reviews._post(case, body, client=http.client_for(config)), code, status)
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("field,value", [("child_session_id", "foreign-child"), ("motion_text", "Changed historical motion")])
def test_historical_request_conflicts_cannot_select_or_create_a_different_child(case, field, value):
    body, _, _, config, _ = _prepare(case)
    _accept(case, body, config)
    changed = {**body, "follow_up": {**body["follow_up"], field: value}}
    before = attempts._snapshot(case)
    actions._error(reviews._post(case, changed, client=http.client_for(replace(config, profiles=()))), "ACTION_REVIEW_REQUEST_CONFLICT")
    assert attempts._snapshot(case) == before


def test_follow_up_can_raise_a_new_question_from_unconfirmed_evidence_without_claiming_closure(halt_host):
    local = attempts._case(halt_host)
    attempts._reserve(local)
    captured = attempts._post(local, attempts._body(local))
    assert captured.status_code == 200, captured.text
    local.captured = captured.json()
    assert local.captured["action_attempts"]["entries"][0]["result"] == "UNCONFIRMED"
    body, _, _, config, _ = _prepare(local)
    source = _accept(local, body, config)
    assert source["action_proposals"]["entries"][0]["review"] == "FOLLOW_UP_RAISED"
    assert source["action_proposals"]["entries"][0]["execution"] == "UNCONFIRMED"
    assert _read(http.client_for(config), CHILD)["outcome"] == "NO_QUORUM"


@pytest.mark.parametrize("mutation", ["session", "context", "child-id", "motion", "child-context", "duplicate-json"])
def test_semantic_child_link_corruption_refuses_read_and_replay_without_writes(case, mutation):
    body, _, _, config, _ = _prepare(case)
    _accept(case, body, config)
    stored = json.loads(_row(case, CHILD)["action_follow_up_json"])
    if mutation == "session":
        stored["session_id"] = "foreign-child"
    elif mutation == "context":
        stored["context_digest"] = "8" * 64
    elif mutation == "child-id":
        stored["link"]["follow_up"]["child_session_id"] = "foreign-child"
    elif mutation == "motion":
        stored["link"]["follow_up"]["motion_text"] = "Changed retained child motion"
    elif mutation == "child-context":
        stored["link"]["child_context_digest"] = "8" * 64
    link = {key: value for key, value in stored["link"].items() if key != "link_digest"}
    stored["link"]["link_digest"] = _hash({"schema": "oegov-action-follow-up-link-v1", **link})
    raw = _canonical(stored)
    if mutation == "duplicate-json":
        raw = raw[:-1] + ',"schema":"oegov-action-follow-up-v1"}'
    _change(case, CHILD, "action_follow_up_json", raw)
    before = attempts._snapshot(case)
    client = http.client_for(config)
    actions._error(client.get(reviews.PREFIX + "/decision", params={"session_id": CHILD}, headers=http.HEADERS),
                   "INVALID_STORED_ACTION_FOLLOW_UP", 500)
    actions._error(reviews._post(case, body, client=client), "INVALID_STORED_ACTION_FOLLOW_UP", 500)
    assert attempts._snapshot(case) == before


def test_retained_child_link_must_match_source_record_even_with_a_valid_rehashed_local_envelope(case):
    body, _, _, config, _ = _prepare(case)
    _accept(case, body, config)
    stored = json.loads(_row(case, CHILD)["action_follow_up_json"])
    stored["link"]["review_record_digest"] = "8" * 64
    link = {key: value for key, value in stored["link"].items() if key != "link_digest"}
    stored["link"]["link_digest"] = _hash({"schema": "oegov-action-follow-up-link-v1", **link})
    _change(case, CHILD, "action_follow_up_json", _canonical(stored))
    before = attempts._snapshot(case)
    actions._error(reviews._post(case, body, client=http.client_for(config)), "ACTION_FOLLOW_UP_CHILD_MISMATCH")
    assert attempts._snapshot(case) == before


@pytest.mark.parametrize("mutation", ["missing-child-context", "motion-context", "boolean-sequence"])
def test_rehashed_source_follow_up_record_cannot_disagree_with_voted_child_context(case, mutation):
    body, _, _, config, _ = _prepare(case)
    _accept(case, body, config)
    stored = json.loads(reviews._stored(case))
    record = stored["entries"][0]
    if mutation == "missing-child-context":
        del record["child_context"]
    elif mutation == "motion-context":
        record["child_context"]["motion_digest"] = "8" * 64
    else:
        record["sequence"] = True
    payload = {key: value for key, value in record.items() if key != "record_digest"}
    record["record_digest"] = _hash({"schema": "oegov-action-review-record-v2", "session_id": http.SID,
                                    "context_digest": body["context_digest"], **payload})
    _change(case, http.SID, "action_reviews_json", _canonical(stored))
    before = attempts._snapshot(case)
    client = http.client_for(config)
    actions._error(client.get(http.BASE + "/decision", headers=http.HEADERS), "INVALID_STORED_ACTION_REVIEWS", 500)
    actions._error(reviews._post(case, body, client=client), "INVALID_STORED_ACTION_REVIEWS", 500)
    assert attempts._snapshot(case) == before


def test_nullable_link_migration_preserves_ordinary_sessions_without_inventing_lineage(case):
    before = finalization._snapshot(case.host.governance_path)
    with closing(sqlite3.connect(case.host.governance_path)) as connection:
        connection.execute("ALTER TABLE council_sessions DROP COLUMN action_follow_up_json")
        connection.commit()
    source = _read(http.client_for(case.config), http.SID)
    assert source["action_follow_up_link"] is None
    assert finalization._snapshot(case.host.governance_path) == before


def _load(case, sid):
    uow = SqliteGovernanceUnitOfWork(str(case.host.governance_path))
    try:
        return SqliteSessionStore(uow).get(sid)
    finally:
        uow.close()


@pytest.mark.parametrize("condition", ["success", "child-collision", "stale-source"])
def test_memory_pair_publishes_both_or_neither_without_mutating_input_revisions(case, condition, monkeypatch):
    body, _, _, config, _ = _prepare(case)
    original = _load(case, http.SID)
    pending = []
    save_pair = SqliteSessionStore.save_follow_up

    def capture_pending(store, source, child):
        pending.append((deepcopy(source), deepcopy(child)))
        return save_pair(store, source, child)

    monkeypatch.setattr(SqliteSessionStore, "save_follow_up", capture_pending)
    _accept(case, body, config)
    assert len(pending) == 1
    source, child = pending[0]
    assert (source.storage_revision, child.storage_revision) == (original.storage_revision, 0)
    store = InMemorySessionStore({http.SID: deepcopy(original)})
    if condition == "child-collision":
        assert store.save(child) == 1
    elif condition == "stale-source":
        assert store.save(original) == original.storage_revision + 1

    def stored():
        return {sid: asdict(session) if (session := store.get(sid)) else None for sid in (http.SID, CHILD)}

    before, inputs = stored(), (asdict(source), asdict(child))
    if condition == "success":
        assert store.save_follow_up(source, child) == (original.storage_revision + 1, 1)
        expected_source, expected_child = deepcopy(source), deepcopy(child)
        expected_source.storage_revision += 1
        expected_child.storage_revision = 1
        assert stored() == {http.SID: asdict(expected_source), CHILD: asdict(expected_child)}
    else:
        with pytest.raises(DomainInvariantError) as error:
            store.save_follow_up(source, child)
        assert error.value.code == "SESSION_REVISION_CONFLICT"
        assert stored() == before
    assert (asdict(source), asdict(child)) == inputs


def test_individually_bounded_child_text_cannot_overflow_complete_ascii_review_motion(case, monkeypatch):
    body, _, _, config, _ = _prepare(case)
    body["follow_up"]["motion_text"] = "λ" * 12000
    assert len(body["follow_up"]["motion_text"]) <= 65536
    motion = {**reviews._motion(case.captured, disposition="FOLLOW_UP"),
              "schema": "oegov-action-review-motion-v2", "follow_up": body["follow_up"]}
    assert len(_canonical(motion)) > 65536
    monkeypatch.setattr(SqliteSessionStore, "save", reviews._forbidden)
    monkeypatch.setattr(SqliteSessionStore, "save_follow_up", reviews._forbidden)
    before = attempts._snapshot(case)
    actions._error(reviews._post(case, body, client=http.client_for(config)), "ACTION_REVIEW_MOTION_TOO_LARGE")
    assert attempts._snapshot(case) == before
