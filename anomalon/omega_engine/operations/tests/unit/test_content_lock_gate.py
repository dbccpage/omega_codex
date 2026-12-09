"""A lock that cannot refuse is a comment.

The estate's most consistent defect class is a gate that structurally cannot
fire -- a 21-agent review enumerated nine of them. This file exists so this gate
is not the tenth. Every check below is written as: make the real defect, watch
the gate name it.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.packaging.constants import (
    CANONICAL_LF_HASH_MODE,
    EXACT_RAW_HASH_MODE,
)
from anomalon.omega_engine.operations.use_cases.governance import content_lock_gate as gate

MARKER = "## 13. Anomalon residual ledger -- LOCKED"

DOCUMENT = "\n".join(
    [
        "# Runbook",
        "",
        "## 12. Something editable",
        "",
        "Free to change.",
        "",
        MARKER,
        "",
        "**Locked for the next review.**",
        "",
        "| item | state |",
        "| --- | --- |",
        "| a | open |",
        "",
    ]
)


# --------------------------------------------------------------------------
# extract_section
# --------------------------------------------------------------------------


def test_a_section_runs_to_the_next_heading_of_equal_level() -> None:
    body = gate.extract_section(DOCUMENT + "\n## 14. After\n\ntail\n", MARKER, None)
    assert body is not None
    assert body.startswith(MARKER)
    assert "| a | open |" in body
    assert "## 14. After" not in body, "the lock must not swallow the next chapter"


def test_a_section_runs_to_a_higher_level_heading_too() -> None:
    body = gate.extract_section(DOCUMENT + "\n# Appendix\n\ntail\n", MARKER, None)
    assert body is not None and "# Appendix" not in body


def test_a_deeper_heading_stays_inside_the_section() -> None:
    """`### Sub` belongs to chapter 13, not after it."""
    text = DOCUMENT + "\n### Sub\n\ndetail\n\n## 14. After\n"
    body = gate.extract_section(text, MARKER, None)
    assert body is not None and "### Sub" in body and "## 14. After" not in body


def test_a_section_runs_to_end_of_file_when_nothing_follows() -> None:
    body = gate.extract_section(DOCUMENT, MARKER, None)
    assert body is not None and body.rstrip().endswith("| a | open |")


def test_an_absent_marker_yields_none() -> None:
    assert gate.extract_section(DOCUMENT, "## 99. Nope", None) is None


def test_the_section_excludes_everything_before_it() -> None:
    body = gate.extract_section(DOCUMENT, MARKER, None)
    assert body is not None and "Free to change." not in body


# --------------------------------------------------------------------------
# Fixtures
# --------------------------------------------------------------------------


@pytest.fixture()
def locked_repo(tmp_path: Path) -> Path:
    (tmp_path / ".git").mkdir()
    (tmp_path / ".agents" / "locks").mkdir(parents=True)
    doc = tmp_path / "runbook.md"
    doc.write_text(DOCUMENT, encoding="utf-8", newline="\n")

    lock = {
        "lock_id": "runbook-s13",
        "path": "runbook.md",
        "section": {"kind": "heading", "start": MARKER, "end": None},
        "hash_mode": CANONICAL_LF_HASH_MODE,
        "byte_length": 0,
        "sha256": "",
        "locked_at": "2026-08-31",
        "locked_by": "test",
        "reason": "Locked for the next review.",
    }
    measured = gate.section_digest(tmp_path, lock)
    assert measured is not None
    lock["byte_length"], lock["sha256"] = measured
    _write_manifest(tmp_path, [lock])
    return tmp_path


def _write_manifest(root: Path, locks: list[dict]) -> None:
    (root / gate.LOCK_MANIFEST).write_text(
        json.dumps(
            {"schema": gate.MANIFEST_SCHEMA, "authority_effect": "None", "locks": locks},
            indent=2,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )


def _codes(findings) -> list[str]:
    return [finding.code for finding in findings]


# --------------------------------------------------------------------------
# The gate must fire on the real defect
# --------------------------------------------------------------------------


def test_an_untouched_section_passes(locked_repo: Path) -> None:
    assert gate.verify_locks(locked_repo) == []


def test_editing_the_locked_section_is_refused(locked_repo: Path) -> None:
    """The incident this gate was written for.

    Chapter 13 was declared locked in prose, the next change edited two of its
    rows, and nothing objected.
    """
    doc = locked_repo / "runbook.md"
    doc.write_text(DOCUMENT.replace("| a | open |", "| a | closed |"), encoding="utf-8")
    assert _codes(gate.verify_locks(locked_repo)) == ["LOCK_SECTION_HASH"]


def test_editing_outside_the_locked_section_is_allowed(locked_repo: Path) -> None:
    """A lock on one chapter must not freeze the document around it.

    Mutation: hash the whole file instead of the section, and this fails --
    which would make the lock unusable and it would be removed.
    """
    doc = locked_repo / "runbook.md"
    doc.write_text(DOCUMENT.replace("Free to change.", "Changed freely."), encoding="utf-8")
    assert gate.verify_locks(locked_repo) == []


def test_a_token_alone_does_not_unlock(locked_repo: Path) -> None:
    """The property that stops UNLOCK becoming a permanent bypass.

    Mutation: treat the token as sufficient and this fails -- one token would
    then disable the lock forever.
    """
    doc = locked_repo / "runbook.md"
    doc.write_text(DOCUMENT.replace("| a | open |", "| a | closed |"), encoding="utf-8")
    findings = gate.verify_locks(locked_repo, unlocked=frozenset({"runbook-s13"}))
    assert _codes(findings) == ["LOCK_SECTION_HASH"]
    assert "may not unlock without re-locking" in findings[0].message


def test_a_token_plus_a_relock_passes(locked_repo: Path) -> None:
    """The intended path: change it, say so, and record the new digest."""
    doc = locked_repo / "runbook.md"
    doc.write_text(DOCUMENT.replace("| a | open |", "| a | closed |"), encoding="utf-8")
    gate.relock(locked_repo, "runbook-s13")
    assert gate.verify_locks(locked_repo, unlocked=frozenset({"runbook-s13"})) == []


def test_deleting_the_locked_chapter_is_refused(locked_repo: Path) -> None:
    """A chapter may not be renamed or removed under its own lock.

    Mutation: treat a missing marker as "nothing to compare" and deletion
    becomes the way around the lock.
    """
    doc = locked_repo / "runbook.md"
    doc.write_text(DOCUMENT.replace(MARKER, "## 13. Renamed"), encoding="utf-8")
    assert _codes(gate.verify_locks(locked_repo)) == ["LOCK_SECTION_MISSING"]


def test_deleting_the_locked_file_is_refused(locked_repo: Path) -> None:
    (locked_repo / "runbook.md").unlink()
    assert _codes(gate.verify_locks(locked_repo)) == ["LOCK_FILE_MISSING"]


def test_a_mistyped_token_is_reported(locked_repo: Path) -> None:
    """Otherwise a typo silently fails to unlock and then confusingly blocks."""
    findings = gate.verify_locks(locked_repo, unlocked=frozenset({"runbok-s13"}))
    assert _codes(findings) == ["LOCK_UNKNOWN_TOKEN"]


def test_a_path_escaping_the_repository_is_refused(locked_repo: Path) -> None:
    lock = gate.load_locks(locked_repo)[0]
    lock["path"] = "../outside.md"
    _write_manifest(locked_repo, [lock])
    assert _codes(gate.verify_locks(locked_repo)) == ["LOCK_PATH_UNSAFE"]


def test_an_unknown_hash_mode_is_refused(locked_repo: Path) -> None:
    lock = gate.load_locks(locked_repo)[0]
    lock["hash_mode"] = "HandWavy"
    _write_manifest(locked_repo, [lock])
    assert _codes(gate.verify_locks(locked_repo)) == ["LOCK_MANIFEST_MALFORMED"]


# --------------------------------------------------------------------------
# Newlines: the reason this uses CanonicalLF
# --------------------------------------------------------------------------


def test_a_crlf_checkout_does_not_break_the_lock(locked_repo: Path) -> None:
    """This is a Windows development host.

    Git materialises text with host-specific newlines, so a raw-byte lock would
    go red on checkout while four-host parity stayed green.
    `sync_cross_host_skills.canonical_file_bytes` already normalises CRLF for
    exactly this reason. Mutation: switch the mode to ExactRawBytes and this
    fails.
    """
    doc = locked_repo / "runbook.md"
    doc.write_bytes(DOCUMENT.replace("\n", "\r\n").encode("utf-8"))
    assert gate.verify_locks(locked_repo) == []


def test_exact_raw_mode_does_notice_a_newline_change(locked_repo: Path) -> None:
    """Negative control for the check above.

    If both modes ignored newlines, the CRLF test would be passing for the wrong
    reason and would tell us nothing.
    """
    lock = gate.load_locks(locked_repo)[0]
    lock["hash_mode"] = EXACT_RAW_HASH_MODE
    measured = gate.section_digest(locked_repo, lock)
    assert measured is not None
    lock["byte_length"], lock["sha256"] = measured
    _write_manifest(locked_repo, [lock])
    assert gate.verify_locks(locked_repo) == []

    (locked_repo / "runbook.md").write_bytes(DOCUMENT.replace("\n", "\r\n").encode("utf-8"))
    assert _codes(gate.verify_locks(locked_repo)) == ["LOCK_SECTION_HASH"]


# --------------------------------------------------------------------------
# The live manifest
# --------------------------------------------------------------------------


def test_the_repository_manifest_verifies() -> None:
    """The two runbook chapters this gate was written for."""
    root = gate.repo_root_from(Path(__file__).resolve())
    locks = gate.load_locks(root)
    assert locks, "the live manifest is empty; this whole gate would be vacuous"
    assert gate.verify_locks(root) == []


def test_the_live_manifest_locks_both_runbook_chapters() -> None:
    root = gate.repo_root_from(Path(__file__).resolve())
    ids = sorted(lock["lock_id"] for lock in gate.load_locks(root))
    assert ids == ["runbook-symbol-game-s13", "runbook-template-s13"]


def test_every_live_lock_names_a_file_that_exists() -> None:
    root = gate.repo_root_from(Path(__file__).resolve())
    missing = [
        lock["lock_id"]
        for lock in gate.load_locks(root)
        if not (root / lock["path"]).is_file()
    ]
    assert missing == []
