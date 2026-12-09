"""Tests for the --farm post-review dispatch hook and intelligence digestion in paper_review.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path
from unittest.mock import patch

import pytest

from omega_engine_governance.domain.intelligence_community import canonical_intelligence_route
from anomalon.omega_engine.research_papers.use_cases.paper_review.cli import (
    StageResult,
    SwarmReviewReceipt,
    main as cli_main,
    run_all,
    trigger_paper_review_digestion,
)
from omega_engine_woland.domain.intelligence_digestion.paper_review_models import (
    PaperReviewDigestRecord,
    ReviewStatus,
)


def _get_digest_path(repo_root: Path) -> Path:
    p = repo_root / canonical_intelligence_route("_intelligence/omega_paper_reviews") / "paper_reviews_digest.jsonl"
    if p.exists():
        return p
    return repo_root / "_intelligence" / "omega_paper_reviews" / "paper_reviews_digest.jsonl"


def _find_farmed_antibodies(repo_root: Path) -> list[Path]:
    files = list((repo_root / ".agents" / "antibodies").glob("ab_*.json"))
    if not files:
        files = list((repo_root / "_ic" / "nara" / "_archive" / "telemetry" / "antibodies").glob("ab_*.json"))
    if not files:
        files = list(repo_root.rglob("ab_*.json"))
    return files


def _create_mock_repo_with_paper(tmp_path: Path) -> tuple[Path, Path]:
    """Helper to scaffold a minimal isolated repository root and research paper."""
    repo_root = tmp_path / "mock_workspace"
    repo_root.mkdir(parents=True, exist_ok=True)
    (repo_root / ".git").mkdir(parents=True, exist_ok=True)
    (repo_root / ".agents" / "antibodies").mkdir(parents=True, exist_ok=True)
    (repo_root / "_intelligence" / "omega_paper_reviews").mkdir(parents=True, exist_ok=True)
    (repo_root / canonical_intelligence_route("_intelligence/omega_paper_reviews")).mkdir(parents=True, exist_ok=True)

    paper_dir = repo_root / "omega_research" / "programs" / "001_mock_paper"
    paper_dir.mkdir(parents=True, exist_ok=True)
    monograph = paper_dir / "001_mock_paper.md"
    monograph.write_text(
        "---\npaper_id: '001_mock_paper'\ntitle: 'Mock Monograph'\n---\n# Abstract\nMock content.",
        encoding="utf-8",
    )
    return repo_root, paper_dir


def test_trigger_paper_review_digestion_missing_receipt(tmp_path: Path) -> None:
    """Receipt file that does not exist returns status FAIL and does not raise."""
    non_existent = tmp_path / "non_existent_receipt.json"
    res = trigger_paper_review_digestion(non_existent, repo_root=tmp_path)
    assert res["status"] == "FAIL"
    assert "Review receipt not found" in res["reason"]


def test_trigger_paper_review_digestion_farm_true_extracts_and_seeds(tmp_path: Path) -> None:
    """Verifies that farm=True digests receipt, writes JSON-L, and farms candidate antibodies into OEEIS."""
    repo_root, _ = _create_mock_repo_with_paper(tmp_path)
    receipt_p = repo_root / "_intelligence" / "omega_paper_reviews" / "mock_paper_receipt.json"

    receipt_payload = {
        "receipt_schema": "omega.swarm_self_review.v1",
        "review_id": "SWARM_REV_20261008_120000",
        "paper_id": "001_mock_paper",
        "paper_path": "omega_research/programs/001_mock_paper/001_mock_paper.md",
        "timestamp_utc": "2026-10-08T12:00:00Z",
        "authority_effect": "None",
        "overall_status": "NEEDS_REVISION",
        "stages": [
            {
                "stage_index": 0,
                "stage_name": "preflight",
                "status": "PASS",
                "errors": [],
                "warnings": [],
            },
            {
                "stage_index": 1,
                "stage_name": "mathematical_foundations",
                "status": "FAIL",
                "errors": [
                    "[G1-math]: Dialect violation: restricted promotional verb 'proves' used without proof certificate",
                    "[G2-mechanization]: Lean 4 elaboration failed on Theorem 3 due to ungrounded sorry admission",
                ],
                "warnings": [
                    "Citation notice: unfollowable external DOI link in bibliography section 4",
                ],
            },
        ],
        "summary": {
            "verdict": "NOT READY FOR ZENODO REPUBLICATION",
            "stages_run": 2,
            "stages_passed": 1,
            "stages_blocked": 1,
            "total_errors": 2,
            "total_warnings": 1,
        },
    }
    receipt_p.write_text(json.dumps(receipt_payload, indent=2), encoding="utf-8")

    res = trigger_paper_review_digestion(receipt_p, repo_root=repo_root, farm=True, verbose=True)
    assert res["status"] == "PASS"
    assert res["record_id"] == "rev_rec_mock_paper_receipt"
    assert res["paper_id"] == "001_mock_paper"
    assert res["accomplishments_count"] == 1
    assert res["failures_count"] == 4  # 1 failed stage + 2 errors + 1 warning

    # Check digest JSON-L emission
    digest_path = _get_digest_path(repo_root)
    assert digest_path.is_file()
    lines = digest_path.read_text(encoding="utf-8").strip().splitlines()
    assert len(lines) == 1
    record = PaperReviewDigestRecord.from_json_line(lines[0])
    assert record.record_id == "rev_rec_mock_paper_receipt"
    assert record.status == ReviewStatus.NEEDS_REVISION

    # Verify candidate antibody farming into OEEIS
    farming_stats = res["antibody_farming"]
    assert farming_stats["farmed_antibodies_count"] >= 1

    catalog_path = repo_root / "omega_engine_epistemic_immune_system" / "antibodies" / "pharmacy_catalog.json"
    if not catalog_path.is_file():
        catalog_path = repo_root / ".agents" / "antibodies" / "pharmacy_catalog.json"
    assert catalog_path.is_file()
    catalog = json.loads(catalog_path.read_text(encoding="utf-8"))
    assert "antibodies" in catalog
    assert len(catalog["antibodies"]) >= 1

    # Check that individual candidate antibody JSON files exist
    antibody_files = _find_farmed_antibodies(repo_root)
    assert len(antibody_files) >= 1
    for ab_f in antibody_files:
        data = json.loads(ab_f.read_text(encoding="utf-8"))
        assert data["pharmacy_status"] == "candidate"
        assert data["authority_effect"] == "None"
        assert "evidence_sha256" in data


def test_trigger_paper_review_digestion_farm_false_skips_farming(tmp_path: Path) -> None:
    """Verifies that farm=False creates digest records but does not invoke antibody farming."""
    repo_root, _ = _create_mock_repo_with_paper(tmp_path)
    receipt_p = repo_root / "_intelligence" / "omega_paper_reviews" / "mock_paper_receipt.json"

    receipt_payload = {
        "receipt_schema": "omega.swarm_self_review.v1",
        "review_id": "SWARM_REV_20261008_120000",
        "paper_id": "001_mock_paper",
        "paper_path": "omega_research/programs/001_mock_paper/001_mock_paper.md",
        "timestamp_utc": "2026-10-08T12:00:00Z",
        "authority_effect": "None",
        "overall_status": "NEEDS_REVISION",
        "stages": [
            {
                "stage_index": 0,
                "stage_name": "preflight",
                "status": "PASS",
                "errors": [],
                "warnings": [],
            },
            {
                "stage_index": 1,
                "stage_name": "gate",
                "status": "BLOCKED",
                "errors": ["[G0-schema]: Malformed json metadata"],
                "warnings": [],
            },
        ],
    }
    receipt_p.write_text(json.dumps(receipt_payload, indent=2), encoding="utf-8")

    res = trigger_paper_review_digestion(receipt_p, repo_root=repo_root, farm=False)
    assert res["status"] == "PASS"
    assert res["antibody_farming"] == {}

    # Verify no antibody files were created
    antibody_files = list((repo_root / ".agents" / "antibodies").glob("ab_*.json"))
    assert len(antibody_files) == 0


def test_run_all_post_review_dispatch_with_farm(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Verifies that run_all with farm=True executes review, writes receipt, and triggers post-review farming."""
    repo_root, paper_dir = _create_mock_repo_with_paper(tmp_path)
    output_receipt = repo_root / "_intelligence" / "omega_paper_reviews" / "test_out_receipt.json"

    st0 = StageResult(0, "preflight", "PASS")
    st1 = StageResult(
        1,
        "math_foundations",
        "FAIL",
        errors=["[G1-math]: Claim hygiene failure: forbidden word 'proves' detected in theorem statement."],
    )
    st2 = StageResult(2, "mechanization", "PASS")
    st3 = StageResult(3, "computation", "PASS")
    st4 = StageResult(4, "pedagogy", "PASS")
    st5 = StageResult(5, "documentation", "PASS")
    st6 = StageResult(6, "packaging", "PASS")

    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_0", lambda *args, **kwargs: st0)
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_1", lambda *args, **kwargs: st1)
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_2", lambda *args, **kwargs: st2)
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_3", lambda *args, **kwargs: st3)
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_4", lambda *args, **kwargs: st4)
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_5", lambda *args, **kwargs: st5)
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_6", lambda *args, **kwargs: st6)

    receipt = run_all(
        paper_path_input=str(paper_dir),
        output_path=str(output_receipt),
        fuel=0,
        verbose=True,
        auto_rebuild=False,
        farm=True,
        digest=True,
    )

    assert isinstance(receipt, SwarmReviewReceipt)
    assert receipt.overall_status == "NEEDS_REVISION"
    assert output_receipt.is_file()

    # Digest stream verification
    digest_path = _get_digest_path(repo_root)
    assert digest_path.is_file()
    lines = digest_path.read_text(encoding="utf-8").strip().splitlines()
    assert len(lines) == 1
    record = PaperReviewDigestRecord.from_json_line(lines[0])
    assert record.status == ReviewStatus.NEEDS_REVISION
    assert len(record.failures) >= 2  # 1 failed stage + 1 gate error

    # Antibody farming verification
    antibody_files = _find_farmed_antibodies(repo_root)
    assert len(antibody_files) >= 1


def test_run_all_post_review_dispatch_no_digest(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Verifies that digest=False disables post-review digest emission and farming."""
    repo_root, paper_dir = _create_mock_repo_with_paper(tmp_path)
    output_receipt = repo_root / "_intelligence" / "omega_paper_reviews" / "test_out_receipt.json"

    st0 = StageResult(0, "preflight", "PASS")
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_0", lambda *args, **kwargs: st0)
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_1", lambda *args, **kwargs: StageResult(1, "s1", "PASS"))
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_2", lambda *args, **kwargs: StageResult(2, "s2", "PASS"))
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_3", lambda *args, **kwargs: StageResult(3, "s3", "PASS"))
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_4", lambda *args, **kwargs: StageResult(4, "s4", "PASS"))
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_5", lambda *args, **kwargs: StageResult(5, "s5", "PASS"))
    monkeypatch.setattr("anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_stage_6", lambda *args, **kwargs: StageResult(6, "s6", "PASS"))

    run_all(
        paper_path_input=str(paper_dir),
        output_path=str(output_receipt),
        fuel=0,
        farm=False,
        digest=False,
    )

    assert output_receipt.is_file()
    digest_path = _get_digest_path(repo_root)
    assert not digest_path.exists()


def test_republication_gate_cli_dispatch_with_farm(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Verifies CLI republication-gate subcommand with --farm and --output."""
    repo_root, paper_dir = _create_mock_repo_with_paper(tmp_path)
    output_receipt = repo_root / "_intelligence" / "omega_paper_reviews" / "repub_gate_receipt.json"

    gate_result = StageResult(
        99,
        "canonical_severe_zenodo_republication_gate",
        "FAIL",
        details={"status": "FAIL", "errors": ["G0-manifest FAIL: The release ZIP must match SHA256SUMS exactly"]},
        errors=["G0-manifest FAIL: The release ZIP must match SHA256SUMS exactly"],
    )
    monkeypatch.setattr(
        "anomalon.omega_engine.research_papers.use_cases.paper_review.cli.run_republication_gate",
        lambda *args, **kwargs: gate_result,
    )

    test_args = [
        "cli.py",
        "republication-gate",
        "--paper-path",
        str(paper_dir),
        "--output",
        str(output_receipt),
        "--farm",
    ]
    monkeypatch.setattr("sys.argv", test_args)

    exit_code = cli_main()
    assert exit_code == 1
    assert output_receipt.is_file()

    # Digest file verification
    digest_path = _get_digest_path(repo_root)
    assert digest_path.is_file()
    lines = digest_path.read_text(encoding="utf-8").strip().splitlines()
    assert len(lines) == 1
    rec = PaperReviewDigestRecord.from_json_line(lines[0])
    assert rec.status == ReviewStatus.FAIL or rec.status == ReviewStatus.BLOCKED
    assert len(rec.failures) >= 1

    # Antibody farming check
    antibody_files = _find_farmed_antibodies(repo_root)
    assert len(antibody_files) >= 1


def test_fail_closed_error_handling_in_dispatch(tmp_path: Path) -> None:
    """Verifies that an unhandled exception in miner/seeder fails closed without crashing."""
    repo_root, _ = _create_mock_repo_with_paper(tmp_path)
    corrupted_receipt = repo_root / "_intelligence" / "omega_paper_reviews" / "bad.json"
    corrupted_receipt.write_text("{not valid json!", encoding="utf-8")

    with patch(
        "omega_engine_woland.use_cases.intelligence_digestion.paper_review_miner.PaperReviewMiner.ingest_single_receipt",
        side_effect=RuntimeError("Simulated filesystem or database failure"),
    ):
        res = trigger_paper_review_digestion(corrupted_receipt, repo_root=repo_root, farm=True)
        assert res["status"] == "FAIL"
        assert "Paper review digestion failed: Simulated filesystem or database failure" in res["reason"]
