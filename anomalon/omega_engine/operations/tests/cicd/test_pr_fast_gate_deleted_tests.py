"""Deleted tests trigger policy checks without becoming pytest targets."""

from pathlib import Path
import subprocess

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import pr_fast_gate


@pytest.mark.parametrize("surviving_test_passes", [True, False])
def test_main_checks_surviving_tests_and_keeps_deletion_triggers(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, surviving_test_passes: bool
) -> None:
    def git(*args: str) -> str:
        result = subprocess.run(
            ["git", *args], cwd=tmp_path, capture_output=True, text=True, check=True
        )
        return result.stdout.strip()

    git("init")
    git("config", "user.name", "Gate test")
    git("config", "user.email", "gate-test@example.invalid")
    deleted = tmp_path / "test_deleted.py"
    deleted.write_text("def test_old(): assert False\n", encoding="utf-8")
    survivor = tmp_path / "test_survivor.py"
    survivor.write_text("def test_live(): assert True\n", encoding="utf-8")
    git("add", "--", "test_deleted.py", "test_survivor.py")
    git("commit", "-m", "base")
    base = git("rev-parse", "HEAD")
    git("rm", "--", "test_deleted.py")
    survivor.write_text(
        f"def test_live():\n    assert {surviving_test_passes}\n", encoding="utf-8"
    )
    git("add", "--", "test_survivor.py")
    git("commit", "-m", "delete obsolete test and change live test")

    seen_policy_paths: list[str] = []

    def policy_check(_root: Path, paths: list[str]) -> pr_fast_gate.CheckResult:
        seen_policy_paths.extend(paths)
        return pr_fast_gate.CheckResult("rule-gate", "PASS")

    monkeypatch.setattr(pr_fast_gate, "check_rule_gate", policy_check)
    # Isolate test selection from unrelated repository-wide static contracts.
    for name in (
        "check_syntax", "check_ruff", "check_line_endings", "check_op_inventory",
        "check_skill_listing", "check_eager_loading",
        "check_f64_contract", "check_provider_channel", "check_py_float_contract",
        "check_pfp_source", "check_language_census", "check_evidence_gate",
        "check_web_dependencies", "check_web", "check_web_e2e",
    ):
        monkeypatch.setattr(
            pr_fast_gate, name,
            lambda *_args: pr_fast_gate.CheckResult("unrelated-static-check", "PASS"),
        )

    result = pr_fast_gate.main(
        ["--root", str(tmp_path), "--base", base, "--workers", "1"]
    )
    assert result == (0 if surviving_test_passes else 1)
    assert "test_deleted.py" in seen_policy_paths
    assert "test_survivor.py" in seen_policy_paths
