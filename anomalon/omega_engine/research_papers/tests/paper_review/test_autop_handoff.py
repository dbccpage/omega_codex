"""Unit tests for automated AutoP receipt handoff in omega-paper-review-swarm."""

from __future__ import annotations

from pathlib import Path
from unittest.mock import patch

from anomalon.omega_engine.research_papers.use_cases.paper_review.cli import (
    find_repo_root,
    trigger_autop_handoff,
)


def test_find_repo_root_discovers_git_anchor(tmp_path: Path) -> None:
    # Setup mock tree
    fake_repo = tmp_path / "mock_repo"
    fake_repo.mkdir()
    (fake_repo / ".git").mkdir()
    (fake_repo / ".agents").mkdir()
    deep_child = fake_repo / "omega_engine_atlas" / "000_projection_obstruction"
    deep_child.mkdir(parents=True)

    root = find_repo_root(deep_child)
    assert root == fake_repo


def test_trigger_autop_handoff_handles_missing_script(tmp_path: Path) -> None:
    dummy_receipt = tmp_path / "dummy_receipt.json"
    dummy_receipt.write_text("{}", encoding="utf-8")

    res = trigger_autop_handoff(dummy_receipt, repo_root=tmp_path)
    assert res["status"] == "SKIPPED"
    assert "orchestrate_autop.py not found" in res["reason"]


def test_trigger_autop_handoff_executes_successfully(tmp_path: Path) -> None:
    dummy_receipt = tmp_path / "dummy_receipt.json"
    dummy_receipt.write_text("{}", encoding="utf-8")

    # Mock script location
    script_dir = tmp_path / ".agents" / "skills" / "auto-oe-autop" / "scripts"
    script_dir.mkdir(parents=True)
    fake_script = script_dir / "orchestrate_autop.py"
    fake_script.write_text("print('AutoP completed')", encoding="utf-8")

    with patch("anomalon.omega_engine.research_papers.use_cases.paper_review.cli._run_cmd") as mock_cmd:
        mock_cmd.return_value = (0, "AutoP run completed. Status: PASS", "")
        res = trigger_autop_handoff(dummy_receipt, repo_root=tmp_path, verbose=False)
        assert res["status"] == "PASS"
        assert "autop_receipt.json" in res["receipt"]
        assert mock_cmd.called
        called_cmd = mock_cmd.call_args[0][0]
        assert "--receipt" in called_cmd
        assert str(dummy_receipt) in called_cmd
