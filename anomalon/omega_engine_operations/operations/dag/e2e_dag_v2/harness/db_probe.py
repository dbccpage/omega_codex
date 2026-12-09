"""SQLite FTS5, SQL migration inspector, and isolated PostgreSQL probe (E6, E7, E12)."""

from __future__ import annotations

from contextlib import contextmanager
import json
import os
from pathlib import Path
import sqlite3
from typing import Any, Iterator, Sequence
import uuid

from .contracts import (
    BLOB_HEAD_EXCERPT_BYTES,
    BLOB_TRUNCATION_THRESHOLD_BYTES,
    compute_sha256_bytes,
)


def create_ephemeral_sqlite(db_path: Path) -> sqlite3.Connection:
    """Create and configure a local SQLite connection with foreign keys enabled."""
    db_path.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(db_path))
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON")
    return conn


def init_dag_v2_sqlite_schema(conn: sqlite3.Connection) -> None:
    """Create DAG v2 SQLite FTS5 schema mirroring omega_memory / codex_reader contracts."""
    conn.executescript(
        """
        CREATE TABLE IF NOT EXISTS snapshots (
            snapshot_revision TEXT PRIMARY KEY,
            snapshot_seq INTEGER NOT NULL,
            is_published INTEGER NOT NULL DEFAULT 0
        );

        CREATE TABLE IF NOT EXISTS claims (
            snapshot_revision TEXT NOT NULL,
            claim_id TEXT NOT NULL,
            code TEXT NOT NULL,
            title TEXT NOT NULL,
            statement TEXT NOT NULL,
            bucket TEXT NOT NULL,
            status_detail TEXT NOT NULL,
            layer TEXT NOT NULL,
            gate_status TEXT NOT NULL,
            statement_sha256 TEXT NOT NULL,
            PRIMARY KEY (snapshot_revision, claim_id),
            FOREIGN KEY (snapshot_revision) REFERENCES snapshots(snapshot_revision) ON DELETE CASCADE
        );

        CREATE VIRTUAL TABLE IF NOT EXISTS claims_fts USING fts5(
            snapshot_revision UNINDEXED,
            claim_id UNINDEXED,
            title,
            statement,
            tokenize='porter unicode61'
        );

        CREATE TABLE IF NOT EXISTS claim_subjects (
            snapshot_revision TEXT NOT NULL,
            claim_id TEXT NOT NULL,
            system TEXT NOT NULL,
            subject_code TEXT NOT NULL,
            PRIMARY KEY (snapshot_revision, claim_id, system, subject_code),
            FOREIGN KEY (snapshot_revision, claim_id) REFERENCES claims(snapshot_revision, claim_id) ON DELETE CASCADE
        );

        CREATE TABLE IF NOT EXISTS edge_transitions (
            snapshot_revision TEXT NOT NULL,
            edge_id TEXT NOT NULL,
            from_id TEXT NOT NULL,
            to_id TEXT NOT NULL,
            kind TEXT NOT NULL,
            is_deductive INTEGER NOT NULL,
            gate_status TEXT NOT NULL,
            PRIMARY KEY (snapshot_revision, edge_id)
        );

        CREATE TABLE IF NOT EXISTS edge_terms_docs (
            snapshot_revision TEXT NOT NULL,
            edge_id TEXT NOT NULL,
            doc_id TEXT NOT NULL,
            approval_status TEXT NOT NULL,
            doc_sha256 TEXT NOT NULL,
            payload_json TEXT NOT NULL,
            PRIMARY KEY (snapshot_revision, edge_id, doc_id)
        );

        CREATE TABLE IF NOT EXISTS artifact_locators (
            snapshot_revision TEXT NOT NULL,
            owner_id TEXT NOT NULL,
            locator_index INTEGER NOT NULL,
            kind TEXT NOT NULL,
            role TEXT NOT NULL,
            payload_json TEXT NOT NULL,
            PRIMARY KEY (snapshot_revision, owner_id, locator_index)
        );

        CREATE TABLE IF NOT EXISTS blobs (
            content_sha256 TEXT PRIMARY KEY,
            storage_key TEXT NOT NULL UNIQUE,
            byte_size INTEGER NOT NULL,
            content_type TEXT NOT NULL,
            body_omitted INTEGER NOT NULL DEFAULT 0,
            is_truncated INTEGER NOT NULL DEFAULT 0,
            head_excerpt TEXT
        );
        """
    )
    conn.commit()


def upsert_dag_v2_sqlite(
    conn: sqlite3.Connection,
    graph: dict[str, Any],
    *,
    snapshot_revision: str = "rev-0001",
    snapshot_seq: int = 1,
    is_published: bool = True,
) -> None:
    """Insert a DAG v2 graph snapshot into SQLite FTS5."""
    conn.execute(
        "INSERT OR REPLACE INTO snapshots (snapshot_revision, snapshot_seq, is_published) VALUES (?, ?, ?)",
        (snapshot_revision, snapshot_seq, 1 if is_published else 0),
    )
    for node in graph.get("nodes", []):
        conn.execute(
            """
            INSERT OR REPLACE INTO claims (
                snapshot_revision, claim_id, code, title, statement,
                bucket, status_detail, layer, gate_status, statement_sha256
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                snapshot_revision,
                node["id"],
                node["code"],
                node["title"],
                node["statement"],
                node["bucket"],
                node["status_detail"],
                node["layer"],
                node["gate_status"],
                node["statement_sha256"],
            ),
        )
        conn.execute(
            "DELETE FROM claims_fts WHERE snapshot_revision = ? AND claim_id = ?",
            (snapshot_revision, node["id"]),
        )
        conn.execute(
            "INSERT INTO claims_fts (snapshot_revision, claim_id, title, statement) VALUES (?, ?, ?, ?)",
            (snapshot_revision, node["id"], node["title"], node["statement"]),
        )
        for subj in node.get("subjects", []):
            conn.execute(
                "INSERT OR REPLACE INTO claim_subjects (snapshot_revision, claim_id, system, subject_code) VALUES (?, ?, ?, ?)",
                (snapshot_revision, node["id"], subj["system"], subj["code"]),
            )
        for idx, loc in enumerate(node.get("artifacts", [])):
            conn.execute(
                """
                INSERT OR REPLACE INTO artifact_locators (
                    snapshot_revision, owner_id, locator_index, kind, role, payload_json
                ) VALUES (?, ?, ?, ?, ?, ?)
                """,
                (snapshot_revision, node["id"], idx, loc["kind"], loc["role"], json.dumps(loc)),
            )

    for edge in graph.get("edges", []):
        conn.execute(
            """
            INSERT OR REPLACE INTO edge_transitions (
                snapshot_revision, edge_id, from_id, to_id, kind, is_deductive, gate_status
            ) VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            (
                snapshot_revision,
                edge["edge_id"],
                edge["from_id"],
                edge["to_id"],
                edge["kind"],
                1 if edge["is_deductive"] else 0,
                edge["gate_status"],
            ),
        )
        for doc in edge.get("edge_terms_docs", []):
            conn.execute(
                """
                INSERT OR REPLACE INTO edge_terms_docs (
                    snapshot_revision, edge_id, doc_id, approval_status, doc_sha256, payload_json
                ) VALUES (?, ?, ?, ?, ?, ?)
                """,
                (
                    snapshot_revision,
                    edge["edge_id"],
                    doc["doc_id"],
                    doc["approval_status"],
                    doc["doc_sha256"],
                    json.dumps(doc),
                ),
            )
    conn.commit()


def query_sqlite_fts_filtered(
    conn: sqlite3.Connection,
    query: str,
    *,
    snapshot_revision: str | None = None,
    subject_code: str | None = None,
    limit: int = 10,
) -> list[dict[str, Any]]:
    """Run E7 snapshot-pinned FTS5 query with pre-LIMIT subject filtering and deterministic tie-break."""
    if snapshot_revision is None:
        row = conn.execute(
            "SELECT snapshot_revision FROM snapshots WHERE is_published = 1 ORDER BY snapshot_seq DESC LIMIT 1"
        ).fetchone()
        if row is None:
            raise AssertionError("No published snapshot found in SQLite store")
        snapshot_revision = str(row["snapshot_revision"])

    if subject_code is not None:
        sql = """
            SELECT c.claim_id, c.snapshot_revision, c.title, c.bucket, bm25(claims_fts) AS rank
            FROM claims_fts
            JOIN claims c
              ON c.snapshot_revision = claims_fts.snapshot_revision
             AND c.claim_id = claims_fts.claim_id
            WHERE claims_fts.snapshot_revision = ?
              AND claims_fts MATCH ?
              AND EXISTS (
                  SELECT 1 FROM claim_subjects cs
                  WHERE cs.snapshot_revision = c.snapshot_revision
                    AND cs.claim_id = c.claim_id
                    AND cs.subject_code = ?
              )
            ORDER BY rank ASC, c.claim_id ASC
            LIMIT ?
        """
        rows = conn.execute(sql, (snapshot_revision, query, subject_code, limit)).fetchall()
    else:
        sql = """
            SELECT c.claim_id, c.snapshot_revision, c.title, c.bucket, bm25(claims_fts) AS rank
            FROM claims_fts
            JOIN claims c
              ON c.snapshot_revision = claims_fts.snapshot_revision
             AND c.claim_id = claims_fts.claim_id
            WHERE claims_fts.snapshot_revision = ?
              AND claims_fts MATCH ?
            ORDER BY rank ASC, c.claim_id ASC
            LIMIT ?
        """
        rows = conn.execute(sql, (snapshot_revision, query, limit)).fetchall()

    return [dict(r) for r in rows]


def build_blob_record(
    storage_key: str,
    raw_bytes: bytes,
    *,
    content_type: str = "application/octet-stream",
) -> dict[str, Any]:
    """Construct E6 blob metadata record truncating >256 KB bodies to <=8 KB UTF-8 head excerpt."""
    byte_size = len(raw_bytes)
    oversized = byte_size > BLOB_TRUNCATION_THRESHOLD_BYTES
    head_excerpt: str | None = None
    if oversized:
        head_excerpt = raw_bytes[:BLOB_HEAD_EXCERPT_BYTES].decode("utf-8", errors="replace")
        while len(head_excerpt.encode("utf-8")) > BLOB_HEAD_EXCERPT_BYTES:
            head_excerpt = head_excerpt[:-1]
    return {
        "content_sha256": compute_sha256_bytes(raw_bytes),
        "storage_key": storage_key,
        "byte_size": byte_size,
        "content_type": content_type,
        "body_omitted": oversized,
        "is_truncated": oversized,
        "head_excerpt": head_excerpt,
    }


def inspect_sql_migrations(sql_paths: Sequence[Path]) -> dict[str, Any]:
    """Read and statically inspect SQL migration files for expected security & schema tokens."""
    if not sql_paths:
        raise AssertionError("inspect_sql_migrations requires at least one SQL file path")
    combined: list[str] = []
    missing: list[str] = []
    for p in sql_paths:
        if not p.exists():
            missing.append(str(p))
        else:
            combined.append(p.read_text(encoding="utf-8"))
    if missing:
        raise AssertionError(f"Missing SQL migration files: {missing}")

    full_sql = "\n".join(combined)
    lower_sql = full_sql.lower()
    return {
        "file_count": len(sql_paths),
        "has_enable_rls": "enable row level security" in lower_sql,
        "has_security_invoker": "security_invoker" in lower_sql,
        "has_search_path_empty": "set search_path = ''" in lower_sql or "set search_path to ''" in lower_sql,
        "has_snapshot_seq": "snapshot_seq" in lower_sql,
        "has_hybrid_filtered": "hybrid_search_claims_filtered" in lower_sql,
        "has_edge_transitions": "edge_transitions" in lower_sql,
        "has_edge_terms_docs": "edge_terms_docs" in lower_sql,
    }


def resolve_pg_dsn() -> str | None:
    """Return configured PostgreSQL DSN from env if present, else None."""
    return os.environ.get("OMEGA_TEST_PG_URI") or os.environ.get("DATABASE_URL")


def require_pg_dsn() -> str:
    """Fail closed when a live PostgreSQL integration check is requested without a DSN."""
    dsn = resolve_pg_dsn()
    if not dsn:
        raise AssertionError(
            "Live PostgreSQL DSN required (set OMEGA_TEST_PG_URI or DATABASE_URL); "
            "no local Postgres or pgserver is installed and silent skips are forbidden."
        )
    return dsn


@contextmanager
def isolated_temp_postgres_db(
    base_dsn: str,
    *,
    use_target_db_directly: bool = False,
) -> Iterator[str]:
    """E12-compliant Postgres DB isolation using psycopg 3.

    When use_target_db_directly=False (default), creates `omega_pg_verify_<hex>`,
    yields its DSN, and drops it on exit.
    When use_target_db_directly=True, aborts with RuntimeError if `omega_memory`
    or `codex_reader` already exists.
    """
    import psycopg
    from urllib.parse import urlparse, urlunparse

    if use_target_db_directly:
        with psycopg.connect(base_dsn) as conn:
            row = conn.execute(
                "SELECT schema_name FROM information_schema.schemata WHERE schema_name IN ('omega_memory', 'codex_reader')"
            ).fetchone()
            if row is not None:
                raise RuntimeError(
                    f"E12 safety abort: target database already contains schema {row[0]!r}"
                )
        yield base_dsn
        return

    temp_db = f"omega_pg_verify_{uuid.uuid4().hex[:12]}"
    parsed = urlparse(base_dsn)
    admin_dsn = urlunparse(parsed._replace(path="/postgres"))
    temp_dsn = urlunparse(parsed._replace(path=f"/{temp_db}"))

    with psycopg.connect(admin_dsn, autocommit=True) as admin_conn:
        admin_conn.execute(f'CREATE DATABASE "{temp_db}"')
    try:
        yield temp_dsn
    finally:
        with psycopg.connect(admin_dsn, autocommit=True) as admin_conn:
            admin_conn.execute(
                "SELECT pg_terminate_backend(pid) FROM pg_stat_activity WHERE datname = %s AND pid <> pg_backend_pid()",
                (temp_db,),
            )
            admin_conn.execute(f'DROP DATABASE IF EXISTS "{temp_db}"')
