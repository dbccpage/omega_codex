"""Tests for CLI entrypoint."""

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

import pytest


def test_cli_generate_and_audit(isolated_temp_dir: Path) -> None:
    paper_dir = isolated_temp_dir / "paper_p001"

    # 1. Run generate
    cmd_gen = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.cli",
        "generate",
        "--id", "P001",
        "--title", "Exact Discrete Monograph",
        "--eadc", "EA:005.coda.001",
        "--output-dir", str(paper_dir),
    ]
    res_gen = subprocess.run(cmd_gen, capture_output=True, text=True, check=False)
    assert res_gen.returncode == 0
    assert (paper_dir / "monograph.md").exists()

    # 2. Run audit-claims on generated monograph
    cmd_audit = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.cli",
        "audit-claims",
        "--file", str(paper_dir / "monograph.md"),
    ]
    res_audit = subprocess.run(cmd_audit, capture_output=True, text=True, check=False)
    assert res_audit.returncode == 0
    assert "CLAIM HYGIENE & BS FIREWALL AUDIT: [PASS]" in res_audit.stdout


def test_cli_red_team_pass(isolated_temp_dir: Path) -> None:
    clean_file = isolated_temp_dir / "clean.md"
    clean_file.write_text("This experimental model supports the bounded statement.\n", encoding="utf-8")

    cmd = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.cli",
        "red-team",
        "--file", str(clean_file),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 0
    assert "[PASS] Zero hand-waving objections found." in res.stdout


def test_cli_anti_skills() -> None:
    cmd = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.cli",
        "anti-skills",
        "--id",
        "ANTI-NOTEBOOK-OUTPUT-DRIFT",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 0
    assert "#66 [BLOCKER] ANTI-NOTEBOOK-OUTPUT-DRIFT" in res.stdout


def test_cli_republication_gate_blocked(isolated_temp_dir: Path) -> None:
    cmd = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.cli",
        "republication-gate",
        "--paper-path",
        str(isolated_temp_dir),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 1
    assert "NOT READY FOR ZENODO REPUBLICATION" in res.stdout


@pytest.mark.skipif(
    not Path("omega_engine_atlas/atlas_catalog.yaml").is_file(),
    reason="Requires Anomalon omega_engine_atlas/atlas_catalog.yaml",
)
def test_cli_reconcile_status() -> None:
    cmd = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.cli",
        "reconcile",
        "status",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 0
    assert "CODA RESEARCH ATLAS RECONCILIATION: [STATUS REPORT]" in res.stdout
    assert "AuthorityEffect:        None" in res.stdout


@pytest.mark.skipif(
    not Path("omega_engine_atlas/atlas_catalog.yaml").is_file(),
    reason="Requires Anomalon omega_engine_atlas/atlas_catalog.yaml",
)
def test_cli_reconcile_asset() -> None:
    cmd = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.cli",
        "reconcile",
        "asset",
        "000_projection_obstruction",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 0
    assert "ATLAS ASSET RECONCILIATION:" in res.stdout
    assert "000_projection_obstruction" in res.stdout


@pytest.mark.skipif(
    not Path("omega_engine_atlas/atlas_catalog.yaml").is_file(),
    reason="Requires Anomalon omega_engine_atlas/atlas_catalog.yaml",
)
def test_cli_reconcile_next() -> None:
    cmd = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.cli",
        "reconcile",
        "next",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 0
    assert "ATLAS ASSET RECONCILIATION:" in res.stdout


def test_cli_verify_channel_e(isolated_temp_dir: Path) -> None:
    paper_dir = Path("omega_engine_atlas/006_vector_and_quantum_observer_geometries")
    if not (paper_dir / "code" / "tests" / "test_coda_q_core_refusals.py").exists():
        return

    cmd = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.cli",
        "verify-channel-e",
        "--paper-path",
        str(paper_dir),
        "--emit-evidence-dir",
        str(isolated_temp_dir),
        "--no-update-bundle",
        "--pretty",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 0
    assert "CHANNEL E RUNTIME VERIFICATION: [PASS / PASS]" in res.stdout
    assert "[CHECK E04] Exact Arithmetic and Malformed Input Refusal: [PASS]" in res.stdout
    assert "[CHECK E05] Certificate and Verifier Tamper Rejection: [PASS]" in res.stdout
    assert (isolated_temp_dir / "adversarial_refusal_receipt.json").exists()
    assert (isolated_temp_dir / "tamper_rejection_receipt.json").exists()


@pytest.mark.skipif(
    importlib.util.find_spec("omega_engine_woland") is None,
    reason="Requires optional Anomalon package omega_engine_woland",
)
def test_cli_research_swarm_audit_coda(tmp_path: Path) -> None:
    cmd = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.research_swarm_cli",
        "--repo-root", str(tmp_path),
        "audit-coda",
        "--vector", "2", "3", "0",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 0, res.stderr
    assert "grade" in json.loads(res.stdout)


@pytest.mark.skipif(
    importlib.util.find_spec("omega_engine_woland") is None,
    reason="Requires optional Anomalon package omega_engine_woland",
)
def test_cli_research_swarm_run_seals_an_envelope_under_the_root(tmp_path: Path) -> None:
    cmd = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.research_swarm_cli",
        "--repo-root", str(tmp_path),
        "run",
        "--objective", "Verify bounded cochain",
        "--vector", "2", "3", "0",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 0, res.stderr
    envelope = json.loads(res.stdout)
    persisted = Path(envelope["persisted_path"]).resolve()
    assert tmp_path.resolve() in persisted.parents
    assert json.loads(persisted.read_text(encoding="utf-8"))["envelope_id"] == envelope["envelope_id"]


def test_cli_research_swarm_refuses_when_woland_absent(tmp_path: Path) -> None:
    help_res = subprocess.run(
        [sys.executable, "-m", "omega_engine_applications.omega_codex_apps.codex_papers.controllers.research_swarm_cli", "--help"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert help_res.returncode == 0, help_res.stderr
    if importlib.util.find_spec("omega_engine_woland") is None:
        refuse_res = subprocess.run(
            [
                sys.executable,
                "-m",
                "omega_engine_applications.omega_codex_apps.codex_papers.controllers.research_swarm_cli",
                "--repo-root", str(tmp_path),
                "audit-coda",
                "--vector", "2", "3", "0",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert refuse_res.returncode == 1
        payload = json.loads(refuse_res.stdout)
        assert payload["status"] == "REFUSED"
        assert payload["error"]["code"] == "WOLAND_SWARM_UNAVAILABLE"


def test_cli_gates_help() -> None:
    cmd = [
        sys.executable,
        "-m",
        "omega_engine_applications.omega_codex_apps.codex_papers.controllers.cli",
        "gates",
        "--help",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 0
    assert "gates" in res.stdout
    assert "--rule" in res.stdout





