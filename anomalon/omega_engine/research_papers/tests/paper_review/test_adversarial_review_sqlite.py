"""SQLite projections cannot silently drop rows or promote a forged receipt."""

from __future__ import annotations

import copy
import json
import sqlite3
from pathlib import Path

import pytest

from anomalon.omega_engine.research_papers.domain.models.paper_review import (
    ReviewBundle,
    canonical_json,
    digest,
)
from anomalon.omega_engine.research_papers.infrastructure.persistence.paper_review_sqlite import (
    read_run,
    save_run,
)
from anomalon.omega_engine.research_papers.tests.paper_review.test_adversarial_review import make_campaign
from anomalon.omega_engine.research_papers.use_cases.paper_review.adversarial import replay


@pytest.fixture
def stored(tmp_path: Path):
    bundle = ReviewBundle.from_dict(make_campaign(tmp_path))
    receipt = replay(bundle, tmp_path)
    database = tmp_path / "review.sqlite"
    save_run(database, "run1", bundle, receipt)
    return database, bundle, receipt


def test_roundtrip_and_immutable_run_id(stored):
    database, bundle, receipt = stored
    assert read_run(database, "run1") == receipt
    with pytest.raises(sqlite3.IntegrityError):
        save_run(database, "run1", bundle, receipt)
    assert read_run(database, "run1") == receipt


@pytest.mark.parametrize(
    "sql",
    [
        "DELETE FROM review_component WHERE paper_id = 'P.core'",
        "DELETE FROM review_challenge WHERE challenge_id = 'A1'",
        "UPDATE review_challenge SET claim_id = 'different'",
        "UPDATE review_component SET status = 'invented'",
        "UPDATE review_run SET receipt_sha256 = '" + "0" * 64 + "'",
    ],
)
def test_missing_mismatched_and_corrupt_records_fail_closed(stored, sql):
    database, _, _ = stored
    with sqlite3.connect(database) as connection:
        connection.execute(sql)
    with pytest.raises(ValueError):
        read_run(database, "run1")


def test_null_totality_and_foreign_keys(stored):
    database, _, _ = stored
    with sqlite3.connect(database) as connection:
        connection.execute("PRAGMA foreign_keys = ON")
        with pytest.raises(sqlite3.IntegrityError):
            connection.execute("UPDATE review_component SET status = NULL")
        with pytest.raises(sqlite3.IntegrityError):
            connection.execute(
                "INSERT INTO review_component VALUES ('absent', 'P', 'COVERED_ATTESTATION')"
            )


def test_missing_run_and_database_fail_closed(stored, tmp_path: Path):
    database, _, _ = stored
    with pytest.raises(ValueError, match="missing or NULL"):
        read_run(database, "absent")
    missing = tmp_path / "absent.sqlite"
    with pytest.raises(ValueError, match="existing regular"):
        read_run(missing, "run1")
    assert not missing.exists()


def test_sql_cannot_promote_no_coverage_to_ready(tmp_path: Path):
    raw = make_campaign(tmp_path)
    raw.update(evidence=[], coverage=[], challenges=[], responses=[], rechecks=[])
    bundle = ReviewBundle.from_dict(raw)
    receipt = replay(bundle, tmp_path)
    assert receipt["status"] == "BLOCKED"
    receipt.update(status="READY_FOR_HUMAN_REVIEW", blockers=[])
    for component in receipt["components"]:
        component["status"] = "COVERED_ATTESTATION"
    with pytest.raises(ValueError, match="recomputed adjudication"):
        save_run(tmp_path / "forged.sqlite", "run1", bundle, receipt)


def test_read_recomputes_decision_even_if_json_hash_was_replaced(stored):
    database, _, receipt = stored
    forged = copy.deepcopy(receipt)
    forged["publication_authorized"] = True
    with sqlite3.connect(database) as connection:
        connection.execute(
            "UPDATE review_run SET receipt_json = ?, receipt_sha256 = ?",
            (
                canonical_json(forged),
                digest(forged),
            ),
        )
    with pytest.raises(ValueError, match="recomputed adjudication"):
        read_run(database, "run1")


def test_projection_insert_failure_rolls_back_run(stored):
    database, bundle, receipt = stored
    with sqlite3.connect(database) as connection:
        connection.execute(
            "CREATE TRIGGER reject_component BEFORE INSERT ON review_component "
            "BEGIN SELECT RAISE(ABORT, 'test insert failure'); END"
        )
    with pytest.raises(sqlite3.IntegrityError, match="test insert failure"):
        save_run(database, "run2", bundle, receipt)
    with sqlite3.connect(database) as connection:
        assert connection.execute(
            "SELECT count(*) FROM review_run WHERE run_id = 'run2'"
        ).fetchone() == (0,)
    assert read_run(database, "run1") == receipt


def test_stored_snapshot_is_explicitly_historical(stored, tmp_path: Path):
    database, bundle, receipt = stored
    (tmp_path / "paper.md").write_text("# Changed after stored review\n", encoding="utf-8")
    assert read_run(database, "run1") == receipt
    assert replay(bundle, tmp_path)["status"] == "BLOCKED"
    assert json.loads(canonical_json(receipt))["publication_authorized"] is False
