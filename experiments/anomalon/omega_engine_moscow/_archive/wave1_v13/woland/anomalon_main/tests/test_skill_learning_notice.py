"""Optional learning presentation cannot relabel persisted work as blocked."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
    INTELLIGENCE_ROOT_ENV,
)
from omega_engine_woland import runtime
from omega_engine_woland.entrypoints.cli import main


def _persist_with_learning(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, learning: dict) -> dict:
    monkeypatch.setenv(INTELLIGENCE_ROOT_ENV, str(tmp_path))
    novella = tmp_path / "work.md"
    novella.write_text("# Host work\n\nImplementation is recorded.\n", encoding="utf-8")

    def notification(repo_root, directory, verdict, *, source, runtime_factory=None):
        assert repo_root == tmp_path
        assert (directory / "receipt.json").is_file()
        assert verdict == "OPEN_RESIDUAL"
        return learning

    monkeypatch.setattr(runtime, "notify_persisted_learning", notification)
    assert (
        main(
            [
                "persist-run",
                "--objective",
                "record implemented host work",
                "--task-key",
                "notice",
                "--novella",
                str(novella),
                "--work-status",
                "completed",
                "--no-digest",
            ]
        )
        == 0
    )
    folder = tmp_path / "_ic" / "woland" / "runs" / "notice"
    summary = json.loads((folder / "summary.json").read_bytes())
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert summary["work_status"] == "completed"
    assert summary["terminal_verdict"] == receipt["terminal_verdict"] == "OPEN_RESIDUAL"
    assert summary["checker_receipt"] is None
    return summary


def test_unconfigured_optional_learning_notice_keeps_work_persisted(tmp_path, monkeypatch, capsys):
    learning = {"overall_status": "BLOCKED", "reason": "CALLER_CONFIGURATION_MISSING"}
    _persist_with_learning(tmp_path, monkeypatch, learning)
    output = capsys.readouterr().out
    assert "[WolandSwarm] Run persisted to " in output
    assert "Optional learning not configured (CALLER_CONFIGURATION_MISSING)" in output
    assert "work remains persisted." in output
    assert "[AutoP] BLOCKED" not in output
    assert learning == {"overall_status": "BLOCKED", "reason": "CALLER_CONFIGURATION_MISSING"}


@pytest.mark.parametrize(
    "status,reason",
    [
        ("BLOCKED", "SOURCE_BYTES_UNAVAILABLE"),
        ("FAILED", "CALLER_CONFIGURATION_MISSING"),
    ],
)
def test_other_learning_failures_stay_visible(tmp_path, monkeypatch, capsys, status, reason):
    learning = {"overall_status": status, "reason": reason}
    _persist_with_learning(tmp_path, monkeypatch, learning)
    output = capsys.readouterr().out
    assert f"[AutoP] {status}: {reason}" in output
    assert "Optional learning not configured" not in output
    assert learning == {"overall_status": status, "reason": reason}
