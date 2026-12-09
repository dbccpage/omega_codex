"""test_pfp_ci_dashboard_cli.py — Unit Tests for PFP Automated CI Dashboard CLI.

AuthorityEffect: None.
Reference: sealed-derivation-v1 (3100c4e), gemini_000.md.
"""

from __future__ import annotations

from fractions import Fraction
import io
import json
from pathlib import Path
import sys
import pytest

from anomalon.omega_engine.operations.frontend.cli.pfp_ci_dashboard_cli import (
    PFPCIDashboardSummary,
    get_head_commit,
    main,
    print_dashboard,
    run_pfp_ci_dashboard,
)


class TestPFPCIDashboard:
    """Test suite for PFP CI dashboard and CLI interface."""

    def test_summary_to_dict_and_digest(self):
        summary = PFPCIDashboardSummary(
            target_version="OEv1.0.0-rc.1",
            head_commit="abcdef123456",
            timestamp="2026-10-03T00:00:00Z",
            fsp_sites=16,
            fsp_links=64,
            fsp_action_descent=Fraction(0, 1),
            fsp_unitarity_certified=True,
            fsp_involution_certified=True,
            majorana_qubits=(1, 2),
            majorana_sweep_trials=4,
            majorana_sharp_boundary_verified=True,
            majorana_acceptance_rate=Fraction(1, 2),
            release_gates_total=50,
            release_gates_passed=50,
            dashboard_verdict="GREEN (PASS)",
            receipt_digest="test_digest",
            authority_effect="None",
        )
        d = summary.to_dict()
        assert d["target_version"] == "OEv1.0.0-rc.1"
        assert d["dashboard_verdict"] == "GREEN (PASS)"
        assert d["release_candidate_gates"]["all_gates_clean"] is True

        digest = summary.canonical_digest()
        assert isinstance(digest, str)
        assert len(digest) == 64

    def test_run_pfp_ci_dashboard_execution(self):
        summary = run_pfp_ci_dashboard(lattice_dim=2, trials=1, seed=42, head_commit="mock_head")
        assert summary.target_version == "OEv1.0.0-rc.1"
        assert summary.head_commit == "mock_head"
        assert summary.dashboard_verdict == "GREEN (PASS)"
        assert summary.fsp_unitarity_certified is True
        assert summary.fsp_involution_certified is True
        assert summary.majorana_sharp_boundary_verified is True
        assert summary.release_gates_total == 50
        assert summary.release_gates_passed == 50
        assert len(summary.receipt_digest) == 64

    def test_print_dashboard(self, capsys):
        summary = run_pfp_ci_dashboard(lattice_dim=2, trials=1, seed=42)
        print_dashboard(summary)
        captured = capsys.readouterr()
        assert "PROPOSAL FIDELITY PROTOCOL (PFP) CI REGRESSION DASHBOARD" in captured.out
        assert "GREEN (PASS)" in captured.out
        assert "RECEIPT SHA-256" in captured.out

    def test_main_cli_default(self, capsys):
        ret = main([])
        assert ret == 0
        captured = capsys.readouterr()
        assert "PROPOSAL FIDELITY PROTOCOL (PFP) CI REGRESSION DASHBOARD" in captured.out

    def test_main_cli_json_and_output(self, tmp_path, capsys):
        out_file = tmp_path / "dashboard_receipt.json"
        ret = main(["--json", "--output", str(out_file), "--trials", "1"])
        assert ret == 0
        captured = capsys.readouterr()
        data = json.loads(captured.out)
        assert data["dashboard_verdict"] == "GREEN (PASS)"
        assert out_file.is_file()
        file_data = json.loads(out_file.read_text(encoding="utf-8"))
        assert file_data["target_version"] == "OEv1.0.0-rc.1"

    def test_main_cli_output_without_json(self, tmp_path, capsys):
        out_file = tmp_path / "dashboard_receipt2.json"
        ret = main(["--output", str(out_file), "--trials", "1"])
        assert ret == 0
        captured = capsys.readouterr()
        assert "Written receipt to:" in captured.out
        assert out_file.is_file()

    def test_get_head_commit(self, monkeypatch):
        commit = get_head_commit()
        assert isinstance(commit, str)
        assert len(commit) > 0

        # Test subprocess exception fallback
        def mock_subprocess_run(*args, **kwargs):
            raise RuntimeError("git failed")

        monkeypatch.setattr("subprocess.run", mock_subprocess_run)
        fallback = get_head_commit()
        assert fallback == "UNKNOWN_COMMIT"
