"""Bounded council navigation metadata. AuthorityEffect: None."""

import sqlite3
from contextlib import closing
from dataclasses import asdict, replace

import pytest

from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.frontend.api import council_decisions as api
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
from omega_engine_governance.tests.integration import test_council_decision_http as http

configured = http.configured
DIRECTORY = "/api/councils/meetings"
ORDERED_IDS = ["-", ".", "..", "/", "0", ":", "A", "A0", "Z", "_", "a", "a.b", "a/../b", "a/b", "a:b", "aa", "z"]


def _session(sid):
    return DeliberationSession(id=Identifier(sid), council_name="Council λ", topic="  Exact café / cafe\u0301\n" + sid)


def _summary(sid):
    return {"session_id": sid, "council_name": "Council λ", "topic": "  Exact café / cafe\u0301\n" + sid,
            "storage_revision": 1}


@pytest.fixture
def directory_host(tmp_path):
    path = tmp_path / "directory.sqlite"
    memory = InMemorySessionStore()
    uow = SqliteGovernanceUnitOfWork(str(path))
    try:
        with uow:
            for sid in reversed(ORDERED_IDS):
                SqliteSessionStore(uow).save(_session(sid))
                memory.save(_session(sid))
    finally:
        uow.close()
    config = api.DecisionApiConfig(path, http.TOKEN, ConfiguredVoteAuthenticator((), clock=lambda: http.NOW))
    return http.client_for(config), config, memory


def _snapshot(config):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.row_factory = sqlite3.Row
        return {table: [dict(row) for row in connection.execute(f"SELECT * FROM {table} ORDER BY rowid")]
                for table in ("council_sessions", "governance_events", "governance_outbox")}


def _sql(config, statement, values=()):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute(statement, values)
        connection.commit()


def _page(client, params=None):
    response = client.get(DIRECTORY, headers=http.HEADERS, params=params or {})
    assert response.status_code == 200, response.text
    assert response.headers["cache-control"] == "no-store"
    return response.json()


def _wire(page):
    return {"items": [asdict(item) for item in page.items], "next_cursor": page.next_cursor,
            "authority_effect": "None"}


def test_authenticated_directory_lists_persisted_metadata(configured):
    client, config, _ = configured
    before = _snapshot(config)
    expected = {"items": [
        {"session_id": http.SID, "council_name": "LogosTechne",
         "topic": "A title distinct from the exact motion", "storage_revision": 1},
        {"session_id": "legacy-session", "council_name": "LogosTechne", "topic": "Advisory", "storage_revision": 1},
    ], "next_cursor": None, "authority_effect": "None"}
    assert _page(client) == expected
    removed_host_settings = replace(config, profiles=(), fixture_runner=None,
                                    authenticator=ConfiguredVoteAuthenticator((), clock=lambda: http.NOW))
    assert _page(http.client_for(removed_host_settings)) == expected
    assert _snapshot(config) == before


def test_binary_keyset_pages_match_sqlite_memory_and_public_api(directory_host, monkeypatch):
    client, config, memory = directory_host
    before = _snapshot(config)

    def no_hydration(*args, **kwargs):
        pytest.fail("Directory hydrated a full aggregate")

    monkeypatch.setattr(SqliteSessionStore, "get", no_hydration)
    monkeypatch.setattr(InMemorySessionStore, "get", no_hydration)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    seen = []
    try:
        def metadata_only(action, table, column, database, trigger):
            if action == sqlite3.SQLITE_READ and table == "council_sessions" and column not in (
                "session_id", "council_name", "topic", "storage_revision",
            ):
                return sqlite3.SQLITE_DENY
            return sqlite3.SQLITE_OK

        uow.connection.set_authorizer(metadata_only)
        cursor = None
        while True:
            params = {"limit": "4", **({"cursor": cursor} if cursor is not None else {})}
            wire = _page(client, params)
            assert wire == _wire(SqliteSessionStore(uow).list_page(limit=4, after_session_id=cursor))
            assert wire == _wire(memory.list_page(limit=4, after_session_id=cursor))
            page_ids = [item["session_id"] for item in wire["items"]]
            seen.extend(page_ids)
            assert wire["items"] == [_summary(sid) for sid in page_ids]
            assert len(wire["items"]) <= 4
            if wire["next_cursor"] is None:
                break
            assert wire["next_cursor"] == page_ids[-1], "Cursor must refer to returned, not lookahead, row"
            cursor = wire["next_cursor"]
    finally:
        uow.close()
    assert seen == ORDERED_IDS
    assert _snapshot(config) == before
    assert _page(client, {"limit": "4", "cursor": "a/"})["items"] == [_summary(sid) for sid in ["a/../b", "a/b", "a:b", "aa"]]
    assert _page(client, {"cursor": "z" * 256}) == {"items": [], "next_cursor": None, "authority_effect": "None"}


def test_default_maximum_empty_and_exact_page_boundaries(directory_host):
    client, config, _ = directory_host
    _sql(config, "DELETE FROM council_sessions")
    assert _page(client) == {"items": [], "next_cursor": None, "authority_effect": "None"}
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        with uow:
            for index in range(51):
                SqliteSessionStore(uow).save(_session(f"session-{index:02}"))
    finally:
        uow.close()
    default = _page(client)
    assert len(default["items"]) == 20 and default["next_cursor"] == "session-19"
    maximum = _page(client, {"limit": "50"})
    assert len(maximum["items"]) == 50 and maximum["next_cursor"] == "session-49"
    final = _page(client, {"limit": "1", "cursor": maximum["next_cursor"]})
    assert final == {"items": [_summary("session-50")], "next_cursor": None, "authority_effect": "None"}


@pytest.mark.parametrize("params", [
    [("limit", value)] for value in ("0", "51", "01", "1.0", "true", "+1", " 1", "١", "１", "-1", "")
] + [
    [("cursor", value)] for value in ("", " A", "A ", "é", "A?x=1&limit=50", "x" * 257)
] + [
    [("limit", "1"), ("limit", "1")], [("cursor", "A"), ("cursor", "Z")], [("private-unknown", "secret")],
])
def test_invalid_query_refuses_before_storage_without_echo(directory_host, monkeypatch, params):
    client, _, _ = directory_host

    def forbidden(*args, **kwargs):
        pytest.fail("Invalid directory query opened storage")

    monkeypatch.setattr(api, "SqliteGovernanceUnitOfWork", forbidden)
    response = client.get(DIRECTORY, headers=http.HEADERS, params=params)
    assert response.status_code == 422, response.text
    assert response.json() == {"detail": {"code": "INVALID_DECISION_REQUEST"}}
    assert response.headers["cache-control"] == "no-store"


@pytest.mark.parametrize("headers,status,code", [
    ({}, 401, "OPERATOR_CREDENTIAL_REQUIRED"),
    ({"Authorization": "Bearer wrong-private-token"}, 403, "OPERATOR_CREDENTIAL_REFUSED"),
])
def test_authentication_precedes_invalid_query_and_storage(directory_host, monkeypatch, headers, status, code):
    client, _, _ = directory_host
    monkeypatch.setattr(api, "SqliteGovernanceUnitOfWork", lambda *a: pytest.fail("Unauthorized storage access"))
    response = client.get(DIRECTORY + "?limit=private&unexpected=private", headers=headers)
    assert response.status_code == status
    assert response.json() == {"detail": {"code": code}}
    assert response.headers["cache-control"] == "no-store"


def test_corrupt_fixture_payload_is_listed_but_full_read_remains_fail_closed(configured):
    client, config, _ = configured
    _sql(config, "UPDATE council_sessions SET fixture_observations_json=? WHERE session_id=?", ("{private invalid blob", http.SID))
    before = _snapshot(config)
    assert [item["session_id"] for item in _page(client)["items"]] == [http.SID, "legacy-session"]
    response = client.get(http.BASE + "/decision", headers=http.HEADERS)
    assert response.status_code == 500
    assert response.json() == {"detail": {"code": "INVALID_STORED_FIXTURE_OBSERVATIONS"}}
    assert _snapshot(config) == before


@pytest.mark.parametrize("field,value", [
    ("session_id", " leading-space"), ("council_name", b"private-blob"),
    ("council_name", "λ" * 513), ("topic", "é" * 2049),
    ("storage_revision", 0), ("storage_revision", 1.5),
])
def test_selected_malformed_metadata_refuses_without_leaking_or_writing(directory_host, field, value):
    client, config, _ = directory_host
    _sql(config, f"UPDATE council_sessions SET {field}=? WHERE session_id=?", (value, ORDERED_IDS[0]))
    before = _snapshot(config)
    response = client.get(DIRECTORY, headers=http.HEADERS)
    assert response.status_code == 500, response.text
    assert response.json() == {"detail": {"code": "INVALID_STORED_SESSION_SUMMARY"}}
    assert _snapshot(config) == before


def test_keyset_continuation_is_live_and_restart_can_see_new_rows(directory_host):
    client, config, _ = directory_host
    first = _page(client, {"limit": "8"})
    assert first["next_cursor"] == "A0"
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        with uow:
            for sid in ("00-before-cursor", "B-after-cursor"):
                SqliteSessionStore(uow).save(_session(sid))
    finally:
        uow.close()
    reopened = http.client_for(config)
    continued = _page(reopened, {"limit": "50", "cursor": first["next_cursor"]})
    assert "B-after-cursor" in [row["session_id"] for row in continued["items"]]
    assert "00-before-cursor" not in [row["session_id"] for row in continued["items"]]
    restarted = _page(reopened, {"limit": "50"})
    assert "00-before-cursor" in [row["session_id"] for row in restarted["items"]]


def test_both_store_ports_reject_coercive_page_arguments(directory_host):
    _, config, memory = directory_host
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        for store in (SqliteSessionStore(uow), memory):
            for arguments in ({"limit": True}, {"limit": 0}, {"limit": 51}, {"limit": 1.0},
                              {"limit": "1"}, {"after_session_id": ""}, {"after_session_id": " A"}):
                with pytest.raises(DomainInvariantError) as refused:
                    store.list_page(**arguments)
                assert refused.value.code == "INVALID_SESSION_PAGE_REQUEST"
    finally:
        uow.close()


def test_only_bounded_selected_metadata_including_lookahead_is_validated(directory_host):
    client, config, _ = directory_host
    _sql(config, "UPDATE council_sessions SET topic=? WHERE session_id='z'", (b"private-corrupt-topic",))
    assert _page(client, {"limit": "1"}) == {
        "items": [_summary("-")], "next_cursor": "-", "authority_effect": "None"}
    response = client.get(DIRECTORY, headers=http.HEADERS, params={"limit": "1", "cursor": "aa"})
    assert response.status_code == 500
    assert response.json() == {"detail": {"code": "INVALID_STORED_SESSION_SUMMARY"}}
    _sql(config, "UPDATE council_sessions SET topic=? WHERE session_id='.'", (b"corrupt-lookahead",))
    response = client.get(DIRECTORY, headers=http.HEADERS, params={"limit": "1"})
    assert response.status_code == 500
    assert response.json() == {"detail": {"code": "INVALID_STORED_SESSION_SUMMARY"}}


def test_empty_legacy_text_is_visible_and_memory_summary_revision_is_strict(directory_host):
    client, config, memory = directory_host
    _sql(config, "UPDATE council_sessions SET council_name='', topic='' WHERE session_id='-'")
    memory._sessions["-"].council_name = memory._sessions["-"].topic = ""
    expected = {"session_id": "-", "council_name": "", "topic": "", "storage_revision": 1}
    assert _page(client, {"limit": "1"})["items"] == [expected]
    assert _wire(memory.list_page(limit=1))["items"] == [expected]
    memory._sessions["-"].storage_revision = True
    with pytest.raises(DomainInvariantError) as refused:
        memory.list_page(limit=1)
    assert refused.value.code == "INVALID_STORED_SESSION_SUMMARY"
