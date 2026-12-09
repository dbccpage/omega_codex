"""Unit tests for CorporaScraper.

Tests parsing of anti-patterns, teamwork handoffs, antibody farming integration,
and archival manifest generation.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_woland.use_cases.intelligence_digestion.corpora_scraper import (
    ANTI_PATTERNS_REGISTRY_SCHEMA,
    CORPORA_MANIFEST_SCHEMA,
    TEAMWORK_INDEX_SCHEMA,
    CorporaScraper,
    _parse_frontmatter,
)


def test_parse_frontmatter() -> None:
    content = """---
pattern_id: AP_PY_001
name: blanket_mypy_ignore
category: anti_pattern
language: python
---
# Content Title
Some markdown body.
"""
    fm, body = _parse_frontmatter(content)
    assert fm["pattern_id"] == "AP_PY_001"
    assert fm["name"] == "blanket_mypy_ignore"
    assert fm["language"] == "python"
    assert "Some markdown body." in body


def test_corpora_scraper_mock_cycle(tmp_path: Path) -> None:
    # Setup mock repo root
    repo_root = tmp_path
    agents_dir = repo_root / ".agents"
    ap_dir = agents_dir / "anti_pattern" / "python"
    ap_dir.mkdir(parents=True)

    # Mock anti-pattern file
    ap_file = ap_dir / "AP_PY_001_sample.md"
    ap_file.write_text(
        """---
pattern_id: AP_PY_001
name: test_pattern
category: anti_pattern
language: python
dual_pattern: HP_PY_001
---
# Title

## Description
A test description.

## Detection Signature
A regex.

## Hazard & Failure Mode
Causes breakage.

## Dual Healthy Pattern
See HP_PY_001.
""",
        encoding="utf-8",
    )

    # Mock teamwork directory
    tw_session_dir = agents_dir / "teamwork" / "auditor_1"
    tw_session_dir.mkdir(parents=True)

    handoff = tw_session_dir / "handoff.md"
    handoff.write_text(
        """# Forensic Audit Report
**Work Product**: Test Product
**Auditor**: `auditor_1`
**Verdict**: **INTEGRITY VIOLATION** (REJECT)

| # | Forensic Check | Outcome | Key Finding |
|---|---|---|---|
| 1 | **Static Analysis** | **FAIL** | Canned packet logs detected. |

- In Iteration 1, uncertified axiom injection detected.
""",
        encoding="utf-8",
    )

    test_file = tw_session_dir / "test_sample.py"
    test_file.write_text("def test_ok(): pass\n", encoding="utf-8")

    # Mock mirror hosts
    for host in [".claude", ".codex"]:
        mirror_ap = repo_root / host / "anti_pattern"
        mirror_ap.mkdir(parents=True)
        (mirror_ap / "dummy.txt").write_text("dummy", encoding="utf-8")

    scraper = CorporaScraper(repo_root)

    # Test Dry Run
    dry_result = scraper.execute_mining_and_archival(dry_run=True)
    assert dry_result["status"] == "DRY_RUN"
    assert dry_result["anti_patterns_found"] == 1
    assert dry_result["teamwork_sessions_found"] == 1

    # Verify source directories still exist
    assert ap_file.exists()
    assert handoff.exists()

    # Test Live Execution
    manifest = scraper.execute_mining_and_archival(dry_run=False)
    assert manifest["schema_version"] == CORPORA_MANIFEST_SCHEMA
    assert manifest["status"] == "TERMINALLY_DIGESTED"
    assert manifest["anti_patterns"]["patterns_count"] == 1
    assert manifest["teamwork"]["sessions_count"] == 1

    # Verify sources moved
    assert not (agents_dir / "anti_pattern").exists()
    assert not (agents_dir / "teamwork").exists()

    # Divergent mirrors retain their distinct bytes.
    for host in [".claude", ".codex"]:
        assert (repo_root / host / "anti_pattern" / "dummy.txt").read_text() == "dummy"

    # Verify destinations exist in archive
    arch_ap = repo_root / "intelligence_community/nara/_archive/anti_pattern"
    assert arch_ap.is_dir()
    assert (arch_ap / "python" / "AP_PY_001_sample.md").exists()

    arch_tw = repo_root / "intelligence_community/nara/_archive/teamwork"
    assert arch_tw.is_dir()
    assert (arch_tw / "auditor_1" / "handoff.md").exists()

    # Verify manifest & registries written
    registry_file = repo_root / "intelligence_community/nara/_archive/anti_patterns_registry.json"
    assert registry_file.exists()
    reg_data = json.loads(registry_file.read_text(encoding="utf-8"))
    assert reg_data["schema_version"] == ANTI_PATTERNS_REGISTRY_SCHEMA
    assert len(reg_data["patterns"]) == 1

    index_file = repo_root / "intelligence_community/nara/_archive/teamwork_archive_index.json"
    assert index_file.exists()
    idx_data = json.loads(index_file.read_text(encoding="utf-8"))
    assert idx_data["schema_version"] == TEAMWORK_INDEX_SCHEMA
    assert len(idx_data["sessions"]) == 1
    session_data = idx_data["sessions"][0]
    assert session_data["session_id"] == "auditor_1"
    assert session_data["verdict"] == "**INTEGRITY VIOLATION** (REJECT)"
    assert len(session_data["test_scripts"]) == 1


def test_dry_run_does_not_create_or_change_files(tmp_path: Path) -> None:
    session = tmp_path / ".agents/teamwork/auditor_1"
    session.mkdir(parents=True)
    (session / "handoff.md").write_text("- An unverified certificate bypassed validation.\n", encoding="utf-8")
    before = {p.relative_to(tmp_path): p.read_bytes() for p in tmp_path.rglob("*") if p.is_file()}
    CorporaScraper(tmp_path).execute_mining_and_archival(dry_run=True)
    after = {p.relative_to(tmp_path): p.read_bytes() for p in tmp_path.rglob("*") if p.is_file()}
    assert after == before
    assert not (tmp_path / "_intelligence/archive").exists()


def test_existing_archive_is_never_replaced(tmp_path: Path) -> None:
    source = tmp_path / ".agents/teamwork/session"
    archive = tmp_path / "intelligence_community/nara/_archive/teamwork/session"
    source.mkdir(parents=True)
    archive.mkdir(parents=True)
    (source / "handoff.md").write_bytes(b"current")
    (archive / "handoff.md").write_bytes(b"historical")
    with pytest.raises(FileExistsError):
        CorporaScraper(tmp_path).execute_mining_and_archival()
    assert (source / "handoff.md").read_bytes() == b"current"
    assert (archive / "handoff.md").read_bytes() == b"historical"
