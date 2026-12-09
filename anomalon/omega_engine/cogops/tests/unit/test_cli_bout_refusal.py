"""Woland hand-off failures retain the examination receipt and name the cause."""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

from omega_engine_cognitive_operations.frontend.cli.main import main
from anomalon.omega_engine.operations.domain.rop.result import Err, Refusal

RELATIVE = "omega_engine_governance/tests/sample_test.py"


def _args(tmp_path: Path) -> list[str]:
    target = tmp_path / RELATIVE
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("def test_vacuous():\n    assert True\n", encoding="utf-8")
    return ["--kind", "test", "--path", RELATIVE, "--root", str(tmp_path)]


class _Raising:
    def execute_bout(self, request: object) -> object:
        raise RuntimeError("the city service offline")


class _Refusing:
    def execute_bout(self, request: object) -> object:
        return Err(Refusal("SEAT_UNCONFIGURED", "no seat executor is configured"))


class _Unknown:
    def execute_bout(self, request: object) -> object:
        raise KeyError("unexpected")


def test_service_exception_is_named_and_receipt_kept(tmp_path: Path, capsys) -> None:
    assert main(_args(tmp_path), service=_Raising()) == 1
    captured = capsys.readouterr()
    assert captured.out == "EXECUTION_UNAVAILABLE\n"
    lines = captured.err.splitlines()
    assert lines[-1] == "EXECUTION_UNAVAILABLE: RuntimeError: the city service offline"
    assert sum("VACUOUS_TEST" in line for line in lines[:-1]) == 1


def test_woland_refusal_code_is_reported(tmp_path: Path, capsys) -> None:
    assert main(_args(tmp_path), service=_Refusing()) == 1
    captured = capsys.readouterr()
    assert captured.out == "EXECUTION_UNAVAILABLE\n"
    assert captured.err.splitlines()[-1] == (
        "EXECUTION_UNAVAILABLE: woland refused: SEAT_UNCONFIGURED: no seat executor is configured"
    )


@pytest.mark.parametrize("runtime_exists", [False, True], ids=["missing-module", "missing-export"])
def test_missing_woland_is_an_import_refusal(tmp_path: Path, runtime_exists: bool) -> None:
    package = tmp_path / "omega_engine_woland"
    package.mkdir()
    (package / "__init__.py").touch()
    for directory, filename, definition in (
        ("domain", "models.py", "class WolandBoutRequestV1: pass"),
        ("entrypoints", "cli.py", "def generate_task_key(value): return value"),
    ):
        subpackage = package / directory
        subpackage.mkdir()
        (subpackage / "__init__.py").touch()
        (subpackage / filename).write_text(definition, encoding="utf-8")
    if runtime_exists:
        (package / "runtime.py").touch()

    repo = Path(__file__).resolve().parents[3]
    result = subprocess.run(
        [sys.executable, "-B", "-m", "omega_engine_cognitive_operations.frontend.cli.main", *_args(tmp_path)],
        cwd=tmp_path, env={**os.environ, "PYTHONPATH": str(repo)},
        capture_output=True, text=True, timeout=40, check=False,
    )
    assert result.returncode == 1, result.stderr
    assert result.stdout == "EXECUTION_UNAVAILABLE\n", result.stderr
    errors = result.stderr.splitlines()
    assert errors[-1] == "EXECUTION_UNAVAILABLE: woland import failed: omega_engine_woland.runtime"
    assert sum("VACUOUS_TEST" in line for line in errors[:-1]) == 1


def test_unlisted_exception_is_not_swallowed(tmp_path: Path) -> None:
    with pytest.raises(KeyError):
        main(_args(tmp_path), service=_Unknown())
