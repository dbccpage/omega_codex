"""scripts/green.py: only a full, passing, clean run is GREEN.

AuthorityEffect: None. These tests pin the receipt semantics of the local
one-command gate; they run no cargo or pytest suite themselves.
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[3]


def _load_green():
    spec = importlib.util.spec_from_file_location("omega_green_runner", ROOT / "scripts" / "green.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


green = _load_green()

CLEAN = {"head": "a" * 40, "clean": True, "dirty_paths": []}
DIRTY = {"head": "a" * 40, "clean": False, "dirty_paths": ["tests/test_green_canary.py"]}
PASS = {"status": "PASSED"}
FAIL = {"status": "FAILED"}


def test_only_all_three_passing_steps_on_a_clean_unmoved_tree_are_green() -> None:
    assert green.run_status(list(green.REQUIRED_STEPS), [PASS] * 3, CLEAN, CLEAN) == "GREEN"


def test_a_scoped_passing_run_is_a_partial_pass_never_green() -> None:
    assert green.run_status(["lock"], [PASS], CLEAN, CLEAN) == "PARTIAL_PASS"
    assert green.run_status(["lock", "python"], [PASS, PASS], CLEAN, CLEAN) == "PARTIAL_PASS"


def test_a_dirty_or_moved_worktree_is_not_a_commit_receipt() -> None:
    steps = list(green.REQUIRED_STEPS)
    assert green.run_status(steps, [PASS] * 3, DIRTY, CLEAN) == "PASS_DIRTY_WORKTREE"
    assert green.run_status(steps, [PASS] * 3, CLEAN, DIRTY) == "PASS_DIRTY_WORKTREE"
    moved = {**CLEAN, "head": "b" * 40}
    assert green.run_status(steps, [PASS] * 3, CLEAN, moved) == "PASS_DIRTY_WORKTREE"


def test_any_failed_step_is_red_whatever_the_scope() -> None:
    assert green.run_status(["lock"], [FAIL], CLEAN, CLEAN) == "RED"
    assert green.run_status(list(green.REQUIRED_STEPS), [PASS, FAIL, PASS], CLEAN, CLEAN) == "RED"


def test_scoped_lock_run_writes_a_receipt_that_is_not_green(tmp_path, monkeypatch, capsys) -> None:
    monkeypatch.setattr(green, "step_lock", lambda env, logs: {"step": "lock", "status": "PASSED"})
    monkeypatch.setattr(green, "worktree_state", lambda root=green.ROOT: CLEAN)
    receipt_path = tmp_path / "r.json"
    code = green.main(["--step", "lock", "--receipt", str(receipt_path), "--logs", str(tmp_path / "logs")])
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert code == 0
    assert receipt["status"] == "PARTIAL_PASS"
    assert receipt["green"] is False
    assert receipt["full_scope"] is False
    assert receipt["selected_steps"] == ["lock"]
    assert receipt["required_steps"] == ["lock", "rust", "python"]
    out = capsys.readouterr().out
    assert "PARTIAL PASS" in out
    assert "\nGREEN at" not in out


def _git(repo: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=repo, check=True, capture_output=True)


@pytest.fixture
def repo(tmp_path: Path) -> Path:
    _git(tmp_path, "init", "-q")
    _git(tmp_path, "config", "user.email", "green@example.invalid")
    _git(tmp_path, "config", "user.name", "green")
    (tmp_path / ".gitignore").write_text("ignored/\n", encoding="utf-8")
    (tmp_path / "a.py").write_text("x = 1\n", encoding="utf-8")
    _git(tmp_path, "add", ".")
    _git(tmp_path, "commit", "-q", "-m", "base")
    return tmp_path


def test_an_untracked_test_file_makes_the_worktree_dirty(repo: Path) -> None:
    assert green.worktree_state(repo)["clean"] is True
    (repo / "tests").mkdir()
    (repo / "tests" / "test_green_canary.py").write_text("def test_x(): pass\n", encoding="utf-8")
    state = green.worktree_state(repo)
    assert state["clean"] is False
    assert state["dirty_paths"] == ["tests/test_green_canary.py"]


def test_an_ignored_file_does_not_make_the_worktree_dirty(repo: Path) -> None:
    (repo / "ignored").mkdir()
    (repo / "ignored" / "build.log").write_text("noise\n", encoding="utf-8")
    assert green.worktree_state(repo)["clean"] is True


def test_outside_a_checkout_the_worktree_is_never_clean(tmp_path: Path) -> None:
    state = green.worktree_state(tmp_path / "nowhere")
    assert state["clean"] is False
    assert state["head"] is None


def _totals(text: str) -> dict:
    return green.parse_cargo(text)


OK_LINE = "test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
FAIL_LINE = "test result: FAILED. 2 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"


def test_per_crate_verdicts_name_missing_unexplained_and_failed_members() -> None:
    assert green.crate_verdict("a", 0, _totals(OK_LINE))["verdict"] == "passed"
    assert green.crate_verdict("b", 0, _totals(""))["verdict"] == "missing"
    assert green.crate_verdict("c", 101, _totals(OK_LINE))["verdict"] == "unexplained"
    assert green.crate_verdict("d", 101, _totals("test x ... FAILED\n" + FAIL_LINE))["verdict"] == "failed"
    no_build = "error: could not compile `e` (test \"t\") due to 1 previous error"
    assert green.crate_verdict("e", 101, _totals(no_build))["verdict"] == "failed"


def test_per_crate_step_is_red_when_a_workspace_member_reports_nothing(tmp_path, monkeypatch) -> None:
    logs_by_crate = {"alpha": OK_LINE + "\n", "beta": ""}
    monkeypatch.setattr(green, "workspace_members", lambda cargo, env: sorted(logs_by_crate))

    def fake_run(command, cwd, env, log):
        log.write_text(logs_by_crate[command[3]], encoding="utf-8")
        return 0

    monkeypatch.setattr(green, "_run", fake_run)
    result = green._step_rust_per_crate("cargo", {}, tmp_path, prune=False)
    assert result["status"] == "FAILED"
    assert result["members"] == 2
    assert result["missing_crates"] == ["beta"]
    assert [v["verdict"] for v in result["crates"]] == ["passed", "missing"]
    assert "missing crates: beta" in green._summary_line(result)

    logs_by_crate["beta"] = OK_LINE + "\n"
    result = green._step_rust_per_crate("cargo", {}, tmp_path, prune=False)
    assert result["status"] == "PASSED"
    assert result["passed"] == 6


def _stub_passing_steps(monkeypatch) -> None:
    monkeypatch.setattr(green, "step_lock", lambda env, logs: {"step": "lock", "status": "PASSED"})
    monkeypatch.setattr(green, "step_rust", lambda env, logs, mode, prune: {"step": "rust", "status": "PASSED"})
    monkeypatch.setattr(green, "step_python", lambda env, logs: {"step": "python", "status": "PASSED"})


def _no_step_may_run(monkeypatch) -> None:
    def refuse(*_args):
        raise AssertionError("a step ran although the output path was refused")

    for name in ("step_lock", "step_rust", "step_python"):
        monkeypatch.setattr(green, name, refuse)


def test_the_documented_receipt_inside_a_clean_checkout_is_refused_before_any_step(
    repo: Path, tmp_path_factory, monkeypatch, capsys
) -> None:
    """Re-review finding 1: `--receipt green.json` would dirty the tree it certifies."""
    monkeypatch.setattr(green, "ROOT", repo)
    monkeypatch.chdir(repo)
    _no_step_may_run(monkeypatch)
    logs = tmp_path_factory.mktemp("logs")
    assert green.main(["--receipt", "green.json", "--logs", str(logs)]) == 2
    assert not (repo / "green.json").exists()
    assert green.worktree_state(repo)["clean"] is True
    assert "OUTPUT_INSIDE_WORKTREE: green.json" in capsys.readouterr().err


def test_logs_inside_the_checkout_are_refused_too(repo: Path, monkeypatch) -> None:
    monkeypatch.setattr(green, "ROOT", repo)
    _no_step_may_run(monkeypatch)
    assert green.main(["--logs", str(repo / "run_logs")]) == 2
    assert green.worktree_state(repo)["clean"] is True


def test_a_green_receipt_leaves_the_clean_checkout_clean(repo: Path, tmp_path_factory, monkeypatch) -> None:
    """Stubbed passing checks on a clean temp repo: GREEN, and still clean afterwards."""
    monkeypatch.setattr(green, "ROOT", repo)
    _stub_passing_steps(monkeypatch)
    logs = tmp_path_factory.mktemp("logs")
    receipt_path = repo / "ignored" / "green.json"
    receipt_path.parent.mkdir()
    assert green.main(["--receipt", str(receipt_path), "--logs", str(logs)]) == 0
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert receipt["status"] == "GREEN"
    assert receipt["green"] is True
    after = green.worktree_state(repo)
    assert after["clean"] is True
    assert receipt["revision"] == after["head"]


def test_a_receipt_write_that_dirties_the_tree_downgrades_green(repo: Path, tmp_path_factory, monkeypatch) -> None:
    """The post-write check holds even if the path check were bypassed."""
    monkeypatch.setattr(green, "ROOT", repo)
    monkeypatch.setattr(green, "output_path_problem", lambda path, root=None: None)
    _stub_passing_steps(monkeypatch)
    receipt_path = repo / "green.json"
    assert green.main(["--receipt", str(receipt_path), "--logs", str(tmp_path_factory.mktemp("logs"))]) == 1
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert receipt["status"] == "PASS_DIRTY_WORKTREE"
    assert receipt["green"] is False
    assert "green.json" in receipt["worktree"]["dirty_paths"]


def test_a_downgraded_receipt_never_prints_an_unqualified_green(repo: Path, tmp_path_factory, monkeypatch,
                                                                 capsys) -> None:
    """The status line comes after the last worktree check, so stdout agrees with the receipt."""
    monkeypatch.setattr(green, "ROOT", repo)
    monkeypatch.setattr(green, "output_path_problem", lambda path, root=None: None)
    _stub_passing_steps(monkeypatch)
    receipt_path = repo / "green.json"
    assert green.main(["--receipt", str(receipt_path), "--logs", str(tmp_path_factory.mktemp("logs"))]) == 1
    lines = capsys.readouterr().out.splitlines()
    assert not [line for line in lines if line.startswith("GREEN")]
    assert [line for line in lines if line.startswith("PASS ON A DIRTY WORKTREE")]


def test_output_paths_outside_or_ignored_are_allowed(repo: Path, tmp_path_factory) -> None:
    assert green.output_path_problem(tmp_path_factory.mktemp("out") / "r.json", repo) is None
    assert green.output_path_problem(repo / "ignored" / "r.json", repo) is None
    assert green.output_path_problem(repo / "r.json", repo).startswith("OUTPUT_INSIDE_WORKTREE")


# --- The Python step runs against the Rust binaries Cargo built for this checkout ---

FAKE_CARGO = """
import json, os, sys
from pathlib import Path
crates = Path.cwd()
target = Path(os.environ.get("CARGO_TARGET_DIR") or crates / "target")
exe = ".exe" if os.name == "nt" else ""
if sys.argv[1] == "metadata":
    print(json.dumps({"target_directory": str(target), "packages": [
        {"name": "omega_symbol_game", "targets": [{"name": "omega_symbol_game", "kind": ["bin"]}]},
        {"name": "omega_symbol_game_runtime", "targets": [{"name": "symgam", "kind": ["bin"]},
                                                          {"name": "omega_symbol_game_runtime", "kind": ["lib"]}]}]}))
elif sys.argv[1] == "build":
    if os.environ.get("FAKE_CARGO_FAIL"):
        sys.exit(101)
    (target / "debug").mkdir(parents=True, exist_ok=True)
    for name in ("omega_symbol_game", "symgam"):
        (target / "debug" / (name + exe)).write_bytes(("current " + name).encode())
"""


@pytest.fixture
def cargo(tmp_path: Path) -> list[str]:
    script = tmp_path / "fake_cargo.py"
    script.write_text(FAKE_CARGO, encoding="utf-8")
    return [sys.executable, str(script)]


def _plant(path: Path, content: bytes) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(content)
    return path


def _sha(content: bytes) -> str:
    import hashlib
    return hashlib.sha256(content).hexdigest()


def test_a_stale_default_host_is_never_selected_when_cargo_builds_elsewhere(tmp_path: Path, cargo) -> None:
    """Two host builds: the current one under CARGO_TARGET_DIR, a stale one at the default target/debug."""
    crates = tmp_path / "crates"
    stale = _plant(crates / "target" / "debug" / f"omega_symbol_game{green.EXE}", b"stale build")
    current_target = tmp_path / "current_target"
    # Start from an environment with no host variables, so the expected drop list
    # does not depend on what the shell running this test exported (green.py
    # itself exports two of them to the suite).
    base = {key: value for key, value in os.environ.items() if not green.INHERITED_HOST_ENV.match(key)}
    env = {**base, "CARGO_TARGET_DIR": str(current_target), "OMEGA_SYMBOL_GAME_HOST": str(stale),
           "OMEGA_SANDBOX_HOST": str(stale)}
    logs = tmp_path / "logs"
    logs.mkdir()
    binding = green.bind_native_hosts(cargo, env, logs, crates)
    host = binding["hosts"]["OMEGA_SYMBOL_GAME_HOST"]
    assert Path(host["path"]) == current_target / "debug" / f"omega_symbol_game{green.EXE}"
    assert host["sha256"] == _sha(b"current omega_symbol_game")
    assert binding["env"]["OMEGA_SYMBOL_GAME_HOST"] == host["path"]
    assert "OMEGA_SANDBOX_HOST" not in binding["env"]
    assert binding["dropped_inherited_host_env"] == ["OMEGA_SANDBOX_HOST", "OMEGA_SYMBOL_GAME_HOST"]
    # The stale file is still where path-searching code looks, so the run cannot be bound.
    assert binding["status"] == "UNBOUND"
    assert [entry["path"] for entry in binding["unbound_binaries"]] == [str(stale)]


def test_with_no_other_build_in_reach_the_hosts_are_bound(tmp_path: Path, cargo) -> None:
    crates = tmp_path / "crates"
    crates.mkdir()
    logs = tmp_path / "logs"
    logs.mkdir()
    env = {key: value for key, value in os.environ.items() if key != "CARGO_TARGET_DIR"}
    binding = green.bind_native_hosts(cargo, env, logs, crates)
    assert binding["status"] == "BOUND"
    assert binding["target_directory"] == str(crates / "target")
    assert set(binding["hosts"]) == set(green.NATIVE_HOST_ENVS)
    assert binding["hosts"]["OMEGA_SYMGAM_HOST"]["sha256"] == _sha(b"current symgam")


def test_a_native_build_failure_refuses_the_python_step(tmp_path: Path, cargo) -> None:
    logs = tmp_path / "logs"
    logs.mkdir()
    (tmp_path / "crates").mkdir()
    binding = green.bind_native_hosts(cargo, {**os.environ, "FAKE_CARGO_FAIL": "1"}, logs, tmp_path / "crates")
    assert binding["status"] == "FAILED"
    assert binding["reason"].startswith("NATIVE_BUILD_FAILED")


def _fake_python_root(tmp_path: Path, monkeypatch, cargo) -> tuple[Path, Path]:
    root = tmp_path / "root"
    _plant(root / ".venv" / ("Scripts/python.exe" if os.name == "nt" else "bin/python"), b"")
    monkeypatch.setattr(green, "ROOT", root)
    real_run = green._run

    def run(command, cwd, env, log):
        if "pytest" not in command:
            return real_run(command, cwd, env, log)
        junit = Path(next(arg for arg in command if arg.startswith("--junitxml=")).split("=", 1)[1])
        junit.write_text('<testsuite><testcase classname="t" name="ok"/></testsuite>', encoding="utf-8")
        run.seen_env = env
        return 0

    monkeypatch.setattr(green, "_run", run)
    logs = tmp_path / "logs"
    logs.mkdir()
    return logs, run


def test_passing_tests_against_an_unbound_host_are_not_a_pass(tmp_path: Path, monkeypatch, cargo) -> None:
    logs, _run = _fake_python_root(tmp_path, monkeypatch, cargo)
    crates = tmp_path / "crates"
    stale = _plant(crates / "target" / "release" / f"omega_symbol_game{green.EXE}", b"stale release build")
    env = {key: value for key, value in os.environ.items() if key != "CARGO_TARGET_DIR"}
    result = green.step_python(env, logs, cargo, crates)
    assert result["passed"] == 1
    assert result["status"] == "FAILED"
    assert result["reason"].startswith("UNBOUND_NATIVE_BINARIES")
    assert str(stale) in result["reason"]


def test_a_bound_passing_run_records_the_host_digests_it_used(tmp_path: Path, monkeypatch, cargo) -> None:
    logs, run = _fake_python_root(tmp_path, monkeypatch, cargo)
    crates = tmp_path / "crates"
    crates.mkdir()
    env = {key: value for key, value in os.environ.items() if key != "CARGO_TARGET_DIR"}
    result = green.step_python(env, logs, cargo, crates)
    assert result["status"] == "PASSED"
    host = result["native"]["hosts"]["OMEGA_SYMBOL_GAME_HOST"]
    assert run.seen_env["OMEGA_SYMBOL_GAME_HOST"] == host["path"]
    assert host["sha256"] == _sha(b"current omega_symbol_game")
    assert result["native"]["unchanged_after_tests"] is True
    assert "env" not in result["native"]


def test_a_host_that_changes_during_the_tests_is_not_a_pass(tmp_path: Path, monkeypatch, cargo) -> None:
    logs, run = _fake_python_root(tmp_path, monkeypatch, cargo)
    crates = tmp_path / "crates"
    crates.mkdir()
    inner = green._run

    def rebuilding_run(command, cwd, env, log):
        code = inner(command, cwd, env, log)
        if "pytest" in command:
            Path(env["OMEGA_SYMBOL_GAME_HOST"]).write_bytes(b"rebuilt mid-run")
        return code

    monkeypatch.setattr(green, "_run", rebuilding_run)
    env = {key: value for key, value in os.environ.items() if key != "CARGO_TARGET_DIR"}
    result = green.step_python(env, logs, cargo, crates)
    assert result["status"] == "FAILED"
    assert "NATIVE_BINARY_CHANGED" in result["reason"]
