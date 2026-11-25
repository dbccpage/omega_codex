"""Immutable SQLite projections of review replay, with fail-closed readback.

The JSON bundle remains the portable input. SQL supports per-component and
per-challenge queries across runs; it is neither a proof oracle nor authority.
"""

from __future__ import annotations

import json
import sqlite3
from contextlib import closing
from pathlib import Path
from typing import Any

import apps.codex_papers.infrastructure.rules  # noqa: F401  (registers the native paper-rules adapter)
from apps.codex_papers.domain.models.paper_review import (
    ReviewBundle,
    canonical_json,
    digest,
)
from apps.codex_papers.domain.rules.paper_review_rules import adjudicate

_DDL = """
CREATE TABLE IF NOT EXISTS review_run (
 run_id TEXT PRIMARY KEY NOT NULL CHECK(length(run_id)>0),
 bundle_json TEXT NOT NULL,
 bundle_sha256 TEXT NOT NULL CHECK(length(bundle_sha256)=64),
 receipt_json TEXT NOT NULL,
 receipt_sha256 TEXT NOT NULL CHECK(length(receipt_sha256)=64)
);
CREATE TABLE IF NOT EXISTS review_component (
 run_id TEXT NOT NULL REFERENCES review_run(run_id),
 paper_id TEXT NOT NULL CHECK(length(paper_id)>0),
 status TEXT NOT NULL,
 PRIMARY KEY(run_id, paper_id)
);
CREATE TABLE IF NOT EXISTS review_challenge (
 run_id TEXT NOT NULL REFERENCES review_run(run_id),
 challenge_id TEXT NOT NULL CHECK(length(challenge_id)>0),
 claim_id TEXT NOT NULL,
 status TEXT NOT NULL,
 blocking INTEGER NOT NULL CHECK(blocking IN (0,1)),
 PRIMARY KEY(run_id, challenge_id)
);
"""


def _check_receipt(bundle: ReviewBundle, receipt: dict[str, Any]) -> None:
    if not isinstance(receipt, dict) or not isinstance(receipt.get("custody_errors"), list):
        raise ValueError("receipt must include recorded custody errors")
    expected = adjudicate(bundle, tuple(receipt["custody_errors"]))
    if canonical_json(receipt) != canonical_json(expected):
        raise ValueError("receipt differs from recomputed adjudication")


def save_run(database: Path, run_id: str, bundle: ReviewBundle, receipt: dict[str, Any]) -> None:
    """Insert one immutable run atomically; duplicate IDs never overwrite history."""
    if not run_id or run_id != run_id.strip():
        raise ValueError("explicit run ID required")
    if database.is_symlink():
        raise ValueError("symlink database refused")
    _check_receipt(bundle, receipt)
    with closing(sqlite3.connect(database)) as connection:
        connection.execute("PRAGMA foreign_keys = ON")
        connection.executescript(_DDL)
        with connection:
            connection.execute(
                "INSERT INTO review_run VALUES (?, ?, ?, ?, ?)",
                (
                    run_id,
                    canonical_json(bundle.payload()),
                    digest(bundle.payload()),
                    canonical_json(receipt),
                    digest(receipt),
                ),
            )
            connection.executemany(
                "INSERT INTO review_component VALUES (?, ?, ?)",
                ((run_id, item["paper_id"], item["status"]) for item in receipt["components"]),
            )
            connection.executemany(
                "INSERT INTO review_challenge VALUES (?, ?, ?, ?, ?)",
                (
                    (
                        run_id,
                        item["challenge_id"],
                        item["claim_id"],
                        item["status"],
                        int(item["blocking"]),
                    )
                    for item in receipt["challenges"]
                ),
            )
            _read(connection, run_id)


def _read(connection: sqlite3.Connection, run_id: str) -> dict[str, Any]:
    row = connection.execute(
        "SELECT bundle_json, bundle_sha256, receipt_json, receipt_sha256 "
        "FROM review_run WHERE run_id = ?",
        (run_id,),
    ).fetchone()
    if row is None or any(value is None for value in row):
        raise ValueError("missing or NULL review run")
    bundle = ReviewBundle.from_dict(json.loads(row[0]))
    receipt = json.loads(row[2])
    if digest(bundle.payload()) != row[1] or digest(receipt) != row[3]:
        raise ValueError("corrupted review JSON or digest")
    _check_receipt(bundle, receipt)
    components = connection.execute(
        "SELECT paper_id, status FROM review_component WHERE run_id = ?", (run_id,)
    ).fetchall()
    expected_components = {(item["paper_id"], item["status"]) for item in receipt["components"]}
    challenges = connection.execute(
        "SELECT challenge_id, claim_id, status, blocking FROM review_challenge WHERE run_id = ?",
        (run_id,),
    ).fetchall()
    expected_challenges = {
        (item["challenge_id"], item["claim_id"], item["status"], int(item["blocking"]))
        for item in receipt["challenges"]
    }
    if (
        set(components) != expected_components
        or len(components) != len(expected_components)
        or set(challenges) != expected_challenges
        or len(challenges) != len(expected_challenges)
    ):
        raise ValueError("SQL projection differs from bound receipt")
    return receipt


def read_run(database: Path, run_id: str) -> dict[str, Any]:
    """Read historical observations and rederive policy; no fresh source check.

    Missing databases are not created. Run the replay use case to establish the
    current candidate's source custody, even when this stored projection passes.
    """
    if not database.is_file() or database.is_symlink():
        raise ValueError("existing regular review database required")
    with closing(sqlite3.connect(database.resolve().as_uri() + "?mode=ro", uri=True)) as connection:
        if connection.execute("PRAGMA integrity_check").fetchall() != [("ok",)]:
            raise ValueError("SQLite integrity check failed")
        if connection.execute("PRAGMA foreign_key_check").fetchall():
            raise ValueError("SQLite foreign key check failed")
        return _read(connection, run_id)
