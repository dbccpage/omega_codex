"""Inventory launch must work without PATH and must not quote away source names."""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path

import pytest

from tools import check_functional_ownership as guard


def test_inventory_uses_resolved_git_and_nul_paths(tmp_path, monkeypatch):
    for name in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR",
                 "GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0",
                 "git_object_directory"):
        monkeypatch.setenv(name, "foreign-location")
    monkeypatch.setenv("FUNCTIONAL_INVENTORY_BENIGN_CONTROL", "preserved")
    expected_environment = {key: value for key, value in os.environ.items()
                            if not key.upper().startswith("GIT_")}
    tool = tmp_path.parent / "trusted-git.exe"
    monkeypatch.setattr(guard, "resolve_git_executable", lambda root: tool)
    commands = []

    def output(argv, **kwargs):
        commands.append((argv, kwargs))
        return "pkg/space name.py\0pkg/new\nline.py\0".encode()

    monkeypatch.setattr(guard.subprocess, "check_output", output)
    assert guard.git_paths(tmp_path) == ["pkg/space name.py", "pkg/new\nline.py"]
    assert commands == [
        (
            [
                str(tool),
                "-c",
                "core.longpaths=true",
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
            ],
            {"cwd": tmp_path, "env": expected_environment, "timeout": 60},
        )
    ]
    child_environment = commands[0][1]["env"]
    assert not any(key.upper().startswith("GIT_") for key in child_environment)
    assert child_environment["FUNCTIONAL_INVENTORY_BENIGN_CONTROL"] == "preserved"
    assert os.environ["GIT_DIR"] == "foreign-location"


def test_standalone_git_timeout_emits_failure(tmp_path, monkeypatch, capsys):
    monkeypatch.setattr(guard, "resolve_git_executable", lambda root: tmp_path.parent / "git.exe")

    def timeout(argv, **kwargs):
        assert kwargs["timeout"] == 60
        raise subprocess.TimeoutExpired(argv, kwargs["timeout"])

    monkeypatch.setattr(guard.subprocess, "check_output", timeout)
    assert guard.main() == 1
    report = json.loads(capsys.readouterr().out)
    assert report["status"] == "FAIL"
    assert "FUNCTIONAL_OWNERSHIP_GIT_TIMEOUT" in str(report)


def test_missing_git_refuses_instead_of_an_empty_pass(monkeypatch, capsys):
    monkeypatch.setattr(guard, "resolve_git_executable", lambda root: None)
    assert guard.main() == 1
    assert '"status": "FAIL"' in capsys.readouterr().out


@pytest.mark.parametrize(
    "error", [OSError("cannot start"), subprocess.CalledProcessError(2, ["trusted-git"])]
)
def test_inventory_process_failure_is_not_success(monkeypatch, capsys, error):
    def fail(root):
        raise error

    monkeypatch.setattr(guard, "git_paths", fail)
    assert guard.main() == 1
    assert '"status": "FAIL"' in capsys.readouterr().out


def test_existing_functional_violation_still_fires():
    findings = guard.python_violations("phi1 = sum(values)\n", "pkg/probe.py")
    assert findings == ["pkg/probe.py:1: local arithmetic assigned to named functional"]


def test_unterminated_inventory_cannot_drop_the_final_source(tmp_path, monkeypatch):
    monkeypatch.setattr(guard, "resolve_git_executable", lambda root: tmp_path.parent / "git.exe")
    monkeypatch.setattr(guard.subprocess, "check_output", lambda *a, **kw: b"pkg/probe.py")
    with pytest.raises(RuntimeError, match="INVENTORY_MALFORMED"):
        guard.git_paths(tmp_path)


def test_already_excluded_paths_do_not_trigger_filesystem_queries(monkeypatch, capsys):
    monkeypatch.setattr(
        guard,
        "git_paths",
        lambda root: [
            "tests/large_fixture.py",
            ".agents/skills/large.py",
            "_archive/old.py",
            "docs/paper.md",
        ],
    )

    def forbidden(path):
        raise AssertionError(f"filesystem query for an already excluded path: {path}")

    monkeypatch.setattr(Path, "is_file", forbidden)
    assert guard.main() == 0
    assert '"source_files_checked": 0' in capsys.readouterr().out


def test_bounded_readers_preserve_all_predicates_and_deterministic_order(
    tmp_path, monkeypatch, capsys
):
    sources = {
        "a.py": "phi1 = sum([1])\n",
        "b.py": "def calculate_xi():\n    return 2 + 3\n",
        "c.rs": "pub struct Phi1Functional;\n",
        "d.ipynb": json.dumps(
            {
                "cells": [
                    {"cell_type": "code", "source": ["%%time\n", "x = 1\n"]},
                    {"cell_type": "code", "source": ["%time x\n", "gamma2 = sum([1])\n"]},
                ]
            }
        ),
    }
    for name, content in sources.items():
        (tmp_path / name).write_text(content, encoding="utf-8")
    monkeypatch.setattr(guard, "REPO_ROOT", tmp_path)
    expected = [
        "a.py:1: local arithmetic assigned to named functional",
        "b.py:2: named functional returns local arithmetic",
        "c.rs: duplicate canonical functional type",
        "d.ipynb:cell1:1: local arithmetic assigned to named functional",
    ]
    reports = []
    for names in (list(sources), list(reversed(sources)) + ["a.py"]):
        monkeypatch.setattr(guard, "git_paths", lambda root: names)
        assert guard.main() == 1
        report = json.loads(capsys.readouterr().out)
        assert report["source_files_checked"] == 4
        assert report["violations"] == expected
        assert report["skipped_magic_cells"] == ["d.ipynb:cell0"]
        reports.append(report)
    assert reports[0] == reports[1]
