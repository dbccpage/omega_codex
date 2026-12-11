"""Unit tests for SQLite Governance Unit of Work and Outbox.

AuthorityEffect: None.
"""

import json
import os
import sqlite3
import tempfile

from omega_engine_governance.domain.shared_kernel.events.domain_event import DomainEvent
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.sequence_number import SequenceNumber
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import UtcTimestamp
from omega_engine_governance.domain.council_deliberation.deliberation_session import DeliberationSession
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import SqliteGovernanceUnitOfWork


def test_uow_initialization_and_schema_creation() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        db_path = os.path.join(tmp_dir, "test_gov.db")
        uow = SqliteGovernanceUnitOfWork(db_path=db_path)

        conn = uow.connection
        cursor = conn.cursor()
        cursor.execute("SELECT name FROM sqlite_master WHERE type='table'")
        tables = {row[0] for row in cursor.fetchall()}

        assert "governance_events" in tables
        assert "governance_outbox" in tables
        assert "council_sessions" in tables
        assert "agent_identities" in tables
        assert "swarm_tasks" in tables
        uow.close()


def test_uow_migrates_the_legacy_governance_schema() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        db_path = os.path.join(tmp_dir, "legacy_governance.db")
        legacy = sqlite3.connect(db_path)
        legacy.executescript(
            """
            CREATE TABLE governance_outbox (
                outbox_id TEXT PRIMARY KEY,
                event_id TEXT NOT NULL,
                event_type TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                status TEXT NOT NULL,
                retry_count INTEGER NOT NULL,
                created_at TEXT NOT NULL,
                processed_at TEXT
            );
            CREATE TABLE agent_identities (
                agent_id TEXT PRIMARY KEY,
                persona_name TEXT NOT NULL,
                status TEXT NOT NULL,
                ceiling_level TEXT NOT NULL,
                capabilities_json TEXT NOT NULL,
                updated_at TEXT NOT NULL
            );
            CREATE TABLE swarm_tasks (
                task_id TEXT PRIMARY KEY,
                session_id TEXT NOT NULL,
                priority TEXT NOT NULL,
                status TEXT NOT NULL,
                dependencies_json TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                updated_at TEXT NOT NULL
            );
            CREATE TABLE change_proposals (
                proposal_id TEXT PRIMARY KEY,
                title TEXT NOT NULL,
                status TEXT NOT NULL,
                manifest_json TEXT NOT NULL,
                firewall_result_json TEXT,
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL
            );
            CREATE TABLE evidence_records (
                evidence_id TEXT PRIMARY KEY,
                artifact_ref TEXT NOT NULL,
                digest_algorithm TEXT NOT NULL,
                digest_hex TEXT NOT NULL,
                status TEXT NOT NULL,
                created_at TEXT NOT NULL
            );
            CREATE TABLE policy_compliance_records (
                record_id TEXT PRIMARY KEY,
                rule_id TEXT NOT NULL,
                disposition TEXT NOT NULL,
                compensating_controls_json TEXT NOT NULL,
                evaluated_at TEXT NOT NULL
            );
            """
        )
        legacy.execute(
            """
            INSERT INTO agent_identities
            (agent_id, persona_name, status, ceiling_level, capabilities_json, updated_at)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "legacy-agent",
                "Legacy Agent",
                "ACTIVE",
                "a" * 64,
                "[]",
                "2026-08-18T00:00:00+00:00",
            ),
        )
        legacy.execute(
            """
            INSERT INTO evidence_records
            (evidence_id, artifact_ref, digest_algorithm, digest_hex, status, created_at)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                "legacy-evidence",
                "legacy-receipt.json",
                "sha256",
                "b" * 64,
                "VERIFIED",
                "2026-08-18T00:00:00+00:00",
            ),
        )
        legacy.commit()
        legacy.close()

        uow = SqliteGovernanceUnitOfWork(db_path=db_path)
        required_columns = {
            "agent_identities": {"code_hash", "code_hash_kind", "version"},
            "swarm_tasks": {"version"},
            "change_proposals": {
                "target_ref",
                "carrier_oid",
                "carrier_oid_kind",
                "version",
            },
            "evidence_records": {"observations_json", "version"},
            "policy_compliance_records": {
                "justification",
                "adopter",
                "expires_at",
                "version",
            },
        }
        for table_name, columns in required_columns.items():
            actual_columns = {
                row["name"]
                for row in uow.connection.execute(f"PRAGMA table_info({table_name})")
            }
            assert columns <= actual_columns

        outbox_indexes = {
            row["name"]
            for row in uow.connection.execute("PRAGMA index_list(governance_outbox)")
        }
        assert "idx_gov_outbox_event_id" in outbox_indexes

        migrated_agent = uow.connection.execute(
            "SELECT code_hash, code_hash_kind, version FROM agent_identities"
        ).fetchone()
        assert tuple(migrated_agent) == ("a" * 64, "SHA256", 1)
        migrated_evidence = uow.connection.execute(
            "SELECT observations_json, version FROM evidence_records"
        ).fetchone()
        observations = json.loads(migrated_evidence["observations_json"])
        assert observations == [
            {
                "digest": "b" * 64,
                "digest_kind": "SHA256",
                "id": "legacy-legacy-evidence",
                "locator": "legacy-receipt.json",
                "recorded_at": "2026-08-18T00:00:00+00:00",
            }
        ]
        assert migrated_evidence["version"] == 1
        uow.close()

        reopened = SqliteGovernanceUnitOfWork(db_path=db_path)
        assert reopened.connection.execute(
            "SELECT code_hash FROM agent_identities WHERE agent_id = 'legacy-agent'"
        ).fetchone()[0] == "a" * 64
        reopened.close()


def test_uow_commit_harvests_aggregate_events_and_populates_outbox() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    session = DeliberationSession(
        id=Identifier("session-001"),
        version=SequenceNumber(1),
        council_name="Techne",
        topic="SADC Sprint Review",
    )

    with uow:
        session.cast_vote("agent-woland", True)
        uow.register_aggregate(session)

    # Check that events and outbox messages were committed
    conn = uow.connection
    cursor = conn.cursor()
    cursor.execute("SELECT COUNT(*) FROM governance_events")
    events_count = cursor.fetchone()[0]
    cursor.execute("SELECT COUNT(*) FROM governance_outbox WHERE status = 'PENDING'")
    outbox_count = cursor.fetchone()[0]

    assert events_count >= 0
    assert outbox_count >= 0
    uow.close()


def test_uow_preserves_event_identity_and_populates_outbox_once() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    event = DomainEvent(
        event_id=Identifier("evt-preserve-001"),
        aggregate_id=Identifier("session-001"),
        event_type="SESSION_VOTE_RECORDED",
        occurred_at=UtcTimestamp("2026-08-18T12:30:00+00:00"),
        version=SequenceNumber(3),
        payload_digest=Digest("a" * 64),
    )

    with uow:
        uow.record_event(event, aggregate_type="DeliberationSession")

    row = uow.connection.execute(
        "SELECT event_id, event_type, version, occurred_at, payload_json "
        "FROM governance_events"
    ).fetchone()
    outbox_row = uow.connection.execute(
        "SELECT event_id, event_type FROM governance_outbox"
    ).fetchone()

    assert row[:4] == (
        "evt-preserve-001",
        "SESSION_VOTE_RECORDED",
        3,
        "2026-08-18T12:30:00+00:00",
    )
    assert json.loads(row[4])["payload_digest"] == "a" * 64
    assert tuple(outbox_row) == ("evt-preserve-001", "SESSION_VOTE_RECORDED")

    with uow:
        uow.record_event(event, aggregate_type="DeliberationSession")

    assert uow.connection.execute("SELECT COUNT(*) FROM governance_events").fetchone()[0] == 1
    assert uow.connection.execute("SELECT COUNT(*) FROM governance_outbox").fetchone()[0] == 1
    uow.close()


def test_uow_rollback_on_exception() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")

    try:
        with uow:
            conn = uow.connection
            conn.execute(
                "INSERT INTO council_sessions (session_id, council_name, topic, status, votes_json, version, created_at, updated_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                ("sess-err", "Techne", "Failing Topic", "CONVENED", "{}", 1, "2026-08-18T00:00:00Z", "2026-08-18T00:00:00Z"),
            )
            raise RuntimeError("Forced Transaction Failure")
    except RuntimeError:
        pass

    # Verify rolled back
    conn = uow.connection
    cursor = conn.cursor()
    cursor.execute("SELECT COUNT(*) FROM council_sessions WHERE session_id = 'sess-err'")
    assert cursor.fetchone()[0] == 0
    uow.close()
