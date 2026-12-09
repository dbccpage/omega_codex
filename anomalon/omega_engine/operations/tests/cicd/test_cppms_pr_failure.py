"""A failed ``gh pr create`` makes cppms fail and prints no success line."""

from __future__ import annotations

import subprocess

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import cppms


def _done(returncode: int = 0, stdout: str = "", stderr: str = ""):
    return subprocess.CompletedProcess([], returncode, stdout, stderr)


@pytest.mark.parametrize("pr_returncode", [1, 0])
def test_gh_pr_create_failure_is_a_failure(monkeypatch, capsys, pr_returncode):
    def fake_run(args, capture=False):
        if args[:2] == ["git", "cherry"] and args[2] == "origin/main":
            return _done(0, "+ abc123\n")
        if args[:3] == ["gh", "pr", "list"]:
            return _done(0, "")
        if args[:3] == ["gh", "pr", "create"]:
            return _done(pr_returncode, "https://example.invalid/pr/1\n" if pr_returncode == 0 else "", "boom" if pr_returncode else "")
        if args[:2] == ["git", "rebase"] and "--abort" not in args:
            return _done(1)
        return _done(0)

    monkeypatch.setenv("GIT_TERMINAL_PROMPT", "1")  # restored on teardown; main() resets it
    monkeypatch.setenv("GITHUB_TOKEN", "x")  # restored on teardown; main() deletes it
    monkeypatch.setattr(cppms, "run", fake_run)
    monkeypatch.setattr(cppms, "push", lambda refspec: _done(0 if "refs/heads/cppms-fallback-" in refspec else 1, "", "rejected"))
    monkeypatch.setattr(cppms.sys.stdout, "reconfigure", lambda **_kw: None, raising=False)
    code = cppms.main(["msg"])
    out = capsys.readouterr().out
    if pr_returncode:
        assert code != 0
        assert "Created Pull Request" not in out
    else:
        assert code == 0
        assert "Created Pull Request" in out
