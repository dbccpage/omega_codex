"""Unit tests for Mechanical Hook Gatekeeper interceptors.

Verifies that:
- Forbidden git commands and sweeps are rejected with exit code 2.
- Permitted safe git commands pass cleanly.
- UTF-8 BOM is detected and stripped from written files.
- .agents/hooks/hooks.json conforms to expected JSON structure.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]


def _load_module(module_name: str, file_path: Path):
    spec = importlib.util.spec_from_file_location(module_name, file_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Could not load {file_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


git_guard = _load_module(
    "pre_tool_git_guard", REPO_ROOT / ".agents" / "hooks" / "scripts" / "pre_tool_git_guard.py"
)
bom_linter = _load_module(
    "post_tool_bom_linter", REPO_ROOT / ".agents" / "hooks" / "scripts" / "post_tool_bom_linter.py"
)

evaluate_command = git_guard.evaluate_command
extract_command = git_guard.extract_command
check_and_clean_bom = bom_linter.check_and_clean_bom
extract_paths = bom_linter.extract_paths
UTF8_BOM = bom_linter.UTF8_BOM


def test_git_push_origin_main_is_blocked():
    blocked, reason = evaluate_command("git push origin main")
    assert not blocked
    assert "origin/main" in reason or "origin/master" in reason


def test_git_force_push_is_blocked():
    blocked, reason = evaluate_command("git push --force origin feat/branch")
    assert not blocked
    assert "Force-pushing" in reason

    blocked_f, _ = evaluate_command("git push -f origin feat/branch")
    assert not blocked_f


def test_unbounded_git_add_is_blocked():
    blocked_dot, _ = evaluate_command("git add .")
    assert not blocked_dot

    blocked_all, _ = evaluate_command("git add -A")
    assert not blocked_all

    blocked_star, _ = evaluate_command("git add *")
    assert not blocked_star


def test_unbounded_git_commit_a_is_blocked():
    blocked, _ = evaluate_command("git commit -am 'quick commit'")
    assert not blocked


def test_unquoted_powershell_stash_is_blocked():
    blocked, reason = evaluate_command("git stash drop stash@{0}")
    assert not blocked
    assert "Unquoted PowerShell stash" in reason


def test_quoted_stash_and_safe_commands_are_permitted():
    allowed_stash, _ = evaluate_command("git stash drop 'stash@{0}'")
    assert allowed_stash

    allowed_push, _ = evaluate_command("git push origin feat/safe-branch")
    assert allowed_push

    allowed_add, _ = evaluate_command("git add anomalon/omega_engine/operations/foo.py")
    assert allowed_add


def test_unbounded_pytest_sweep_is_blocked():
    blocked_py, _ = evaluate_command("pytest .")
    assert not blocked_py

    blocked_mod, _ = evaluate_command("py -3.12 -m pytest .")
    assert not blocked_mod

    allowed_scoped, _ = evaluate_command(
        "py -3.12 -m pytest anomalon/omega_engine/operations/tests/hooks/test_mechanical_hooks.py"
    )
    assert allowed_scoped


def test_extract_command_from_payload():
    payload = json.dumps(
        {"tool": "run_command", "arguments": {"CommandLine": "git push origin main"}}
    )
    cmd = extract_command(payload)
    assert cmd == "git push origin main"


def test_bom_detection_and_stripping(tmp_path: Path):
    target = tmp_path / "test_file.py"
    target.write_bytes(UTF8_BOM + b"# Pure python code\nprint('hello')\n")
    assert target.read_bytes().startswith(UTF8_BOM)

    cleaned = check_and_clean_bom(target)
    assert cleaned
    assert not target.read_bytes().startswith(UTF8_BOM)
    assert target.read_bytes() == b"# Pure python code\nprint('hello')\n"


def test_extract_paths_from_payload():
    payload = json.dumps({"tool": "write_to_file", "arguments": {"TargetFile": "foo/bar.py"}})
    paths = extract_paths(payload)
    assert paths == ["foo/bar.py"]


def test_hooks_json_validity():
    hooks_path = REPO_ROOT / ".agents" / "hooks" / "hooks.json"
    assert hooks_path.is_file(), "hooks.json must exist in .agents/hooks/"
    data = json.loads(hooks_path.read_text(encoding="utf-8"))
    assert "hooks" in data
    assert "PreToolUse" in data["hooks"]
    assert "PostToolUse" in data["hooks"]


def test_real_host_envelopes_and_space_paths():
    assert (
        extract_command('{"tool_input":{"command":"git push origin HEAD:main"}}')
        == "git push origin HEAD:main"
    )
    assert not evaluate_command("git push origin HEAD:main")[0]
    assert extract_paths('{"tool_input":{"file_path":"a folder/file.py"}}') == ["a folder/file.py"]
    assert extract_paths("a folder/file.py") == ["a folder/file.py"]


def test_linter_propagates_stderr_failure_and_timeout(tmp_path, monkeypatch):
    import subprocess
    from types import SimpleNamespace

    target = tmp_path / "source.py"
    target.write_text("x = 1\n", encoding="utf-8")
    monkeypatch.setattr(bom_linter.sys, "argv", ["hook", str(target)])
    monkeypatch.setattr(
        bom_linter.subprocess,
        "run",
        lambda *a, **k: SimpleNamespace(returncode=2, stdout="", stderr="No module named ruff"),
    )
    assert bom_linter.main() == 2

    def timeout(*a, **k):
        raise subprocess.TimeoutExpired("ruff", 10)

    monkeypatch.setattr(bom_linter.subprocess, "run", timeout)
    assert bom_linter.main() == 2


def test_binary_bom_is_preserved(tmp_path):
    import pytest

    target = tmp_path / "binary.dat"
    original = UTF8_BOM + b"\xff\x00"
    target.write_bytes(original)
    with pytest.raises(ValueError):
        check_and_clean_bom(target)
    assert target.read_bytes() == original
