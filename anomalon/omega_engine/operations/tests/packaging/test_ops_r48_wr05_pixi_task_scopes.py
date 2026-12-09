"""Scoped Pixi task configuration and pure argument-admission controls."""

from __future__ import annotations

import importlib.util
import os
import subprocess
import sys
from pathlib import Path

import pytest
import tomllib


def repository_root() -> Path:
    return next(
        parent for parent in Path(__file__).resolve().parents
        if (parent / "pyproject.toml").is_file() and (parent / "pixi.toml").is_file()
    )


@pytest.fixture
def menu():
    return tomllib.loads((repository_root() / "pixi.toml").read_text(encoding="utf-8"))


@pytest.fixture
def runner():
    name = "scoped_python_task_under_test"
    spec = importlib.util.spec_from_file_location(
        name, repository_root() / "scripts/run_scoped_python_task.py"
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    previous = sys.modules.get(name)
    sys.modules[name] = module
    try:
        spec.loader.exec_module(module)
        yield module
    finally:
        if previous is None:
            sys.modules.pop(name, None)
        else:
            sys.modules[name] = previous


@pytest.fixture
def workspace(tmp_path):
    root = tmp_path / "repo"
    root.mkdir()
    (root / "test_one.py").write_text("def test_one(): pass\n", encoding="utf-8")
    (root / "test_two.py").write_text("def test_two(): pass\n", encoding="utf-8")
    (root / "tests").mkdir()
    return root


@pytest.mark.parametrize("name", ["test", "test-fast", "lint", "format", "check"])
def test_python_menu_requires_scoped_wrapper(menu, name):
    assert "scripts/run_scoped_python_task.py" in menu["tasks"][name]["cmd"]
    assert "1-3" in menu["tasks"][name]["description"]


def test_generic_check_has_no_native_or_formal_dependency(menu):
    task = menu["tasks"]["check"]
    assert not task.get("depends-on")
    assert task["cmd"].endswith("run_scoped_python_task.py lint")


def test_native_and_formal_commands_are_preserved(menu):
    assert menu["tasks"]["cargo-test"]["cmd"] == "cargo test --manifest-path omega_engine/crates_rs/Cargo.toml"
    assert menu["tasks"]["cargo-check"]["cmd"] == "cargo check --manifest-path omega_engine/crates_rs/Cargo.toml"
    assert menu["tasks"]["lake-build-core"]["cmd"] == "lake --dir lean4 build"
    assert menu["tasks"]["lake-build"]["depends-on"] == ["lake-build-core"]
    assert menu["tasks"]["build-lake"]["depends-on"] == ["lake-build-core"]


def test_pixi_environment_and_wrapper_share_python312(menu):
    assert menu["dependencies"]["python"] == "3.12.*"
    for name in ("test", "test-fast", "lint", "format", "check"):
        assert menu["tasks"][name]["cmd"].startswith("python -I -B ")
        assert "py -3.12" not in menu["tasks"][name]["cmd"]


@pytest.mark.parametrize("mode", ["test", "lint", "format"])
def test_fixed_commands_keep_only_explicit_files(runner, workspace, mode):
    command = runner.command(workspace, mode, ["test_one.py", "test_two.py"])
    prefix = {
        "test": [sys.executable, "-m", "pytest", "-q", "-o", "addopts="],
        "lint": [sys.executable, "-m", "ruff", "check", "--"],
        "format": [sys.executable, "-m", "ruff", "format", "--"],
    }[mode]
    if mode == "test":
        option = command[len(prefix)]
        assert option.startswith("--basetemp=")
        base = Path(option.partition("=")[2])
        assert base.is_absolute()
        assert base.parent == workspace / "scratch" / "pytest_tmp"
        assert base.name.startswith("scoped-") and len(base.name) == 39
        assert base.parent.is_dir() and not base.exists()
        prefix.extend([option, "--"])
    assert command == [*prefix, "test_one.py", "test_two.py"]


@pytest.mark.parametrize("selectors", [
    [], ["test_one.py"] * 4, ["."], ["tests"], ["*.py"],
    ["../outside.py"], ["C:/foreign/test_one.py"], ["note.txt"],
    ["missing.py"], ["test_one.py", "./test_one.py"],
])
def test_broad_missing_or_duplicate_targets_refuse(runner, workspace, selectors):
    with pytest.raises((ValueError, OSError)):
        runner.command(workspace, "test", selectors)


def test_absolute_file_refuses(runner, workspace):
    with pytest.raises(ValueError):
        runner.command(workspace, "test", [str(workspace / "test_one.py")])


@pytest.mark.parametrize("mode", ["lint", "format"])
def test_node_selector_refuses_outside_pytest(runner, workspace, mode):
    with pytest.raises(ValueError, match="NODE_ID_REQUIRES"):
        runner.command(workspace, mode, ["test_one.py::test_one"])


def test_pytest_node_id_stays_on_its_declared_file(runner, workspace):
    command = runner.command(workspace, "test", ["test_one.py::test_one[True]"])
    assert command[-1] == "test_one.py::test_one[True]"


@pytest.mark.parametrize("argv", [["test"], ["test", "test_one.py", "--pyargs"]])
def test_argparse_requires_targets_and_refuses_passthrough(runner, argv):
    with pytest.raises(SystemExit) as failure:
        runner.parse_options(argv)
    assert failure.value.code == 2


def test_fresh_basetemps_preserve_an_existing_owned_sentinel(runner, workspace):
    first = runner.command(workspace, "test", ["test_one.py"])
    first_base = Path(next(value for value in first if value.startswith("--basetemp=")).partition("=")[2])
    first_base.mkdir()
    sentinel = first_base / "owned.txt"
    sentinel.write_text("preserve existing run", encoding="utf-8")
    second = runner.command(workspace, "test", ["test_one.py"])
    second_base = Path(next(value for value in second if value.startswith("--basetemp=")).partition("=")[2])
    assert first_base != second_base
    assert second_base.is_absolute() and second_base.parent == first_base.parent
    assert not second_base.exists()
    assert sentinel.read_text(encoding="utf-8") == "preserve existing run"


@pytest.mark.parametrize("selector", ["./-k.py", ".\\-k.py", "./-tools/test_case.py"])
def test_normalized_option_like_first_component_refuses(runner, workspace, selector):
    (workspace / "-k.py").write_text("pass\n", encoding="utf-8")
    (workspace / "-tools").mkdir()
    (workspace / "-tools/test_case.py").write_text("pass\n", encoding="utf-8")
    with pytest.raises(ValueError):
        runner.command(workspace, "test", [selector])


def test_child_status_replaces_exec(runner, monkeypatch):
    source = Path(runner.__file__).read_text(encoding="utf-8")
    assert "os.execv(" not in source
    seen: dict[str, object] = {}

    def fake_run(invocation, cwd, env, check):
        seen["cwd"] = cwd
        seen["check"] = check
        seen["kept_addopts"] = "PYTEST_ADDOPTS" in env
        return subprocess.CompletedProcess(invocation, 1)

    monkeypatch.setenv("PYTEST_ADDOPTS", "--tb=no")
    monkeypatch.setattr(runner.subprocess, "run", fake_run)
    monkeypatch.setattr(
        runner,
        "command",
        lambda _root, _mode, _selectors: [sys.executable, "-c", "raise SystemExit(1)"],
    )
    with pytest.raises(SystemExit) as failure:
        runner.main(["test", "test_one.py"])
    assert failure.value.code == 1
    assert seen["cwd"] == runner.repository_root()
    assert seen["check"] is False
    assert seen["kept_addopts"] is False
    assert os.environ["PYTEST_ADDOPTS"] == "--tb=no"


def test_owned_alias_to_option_like_target_refuses(runner, workspace):
    target = workspace / "-k.py"
    target.write_text("pass\n", encoding="utf-8")
    alias = workspace / "alias.py"
    try:
        alias.symlink_to(target)
    except OSError as error:
        pytest.skip(f"owned symlink unavailable: {type(error).__name__}")
    with pytest.raises(ValueError, match="NORMALIZED_TARGET_MUST_NOT_BE_OPTION"):
        runner.command(workspace, "test", ["alias.py"])
