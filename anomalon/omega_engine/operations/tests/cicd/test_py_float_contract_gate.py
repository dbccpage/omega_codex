"""Tests for the Python float contract gate. AuthorityEffect: None."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import pr_fast_gate
from anomalon.omega_engine.operations.use_cases.cicd import py_float_contract_gate as gate

PKG = "omega_engine_woland"


def _git(root: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)


def _write(root: Path, rel: str, text: str) -> None:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


@pytest.fixture()
def repo(tmp_path: Path) -> Path:
    _git(tmp_path, "init", "-q")
    _write(tmp_path, f"{PKG}/a.py", "def f(x: float) -> float:\n    return x * 0.5\n")
    contract = {
        "schema": gate.PY_SPEC.schema,
        "authority_effect": "None",
        "sealed": {},
        "legacy_debt": {f"{PKG}/a.py": {"float_annotation": 2, "float_literal": 1}},
    }
    _write(tmp_path, gate.PY_SPEC.contract_rel, json.dumps(contract, indent=2) + "\n")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "-c", "user.email=t@t", "-c", "user.name=t", "commit", "-q", "-m", "base")
    _git(tmp_path, "branch", "-M", "main")
    return tmp_path


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("x: float = 0.5\n", {"float_annotation": [1], "float_literal": [1]}),
        ("y = float(z)\n", {"float_call": [1]}),
        ("t = 1e-9\n", {"float_literal": [1]}),
        ("def f() -> float | None: ...\n", {"float_annotation": [1]}),
        ("ok = type(v) is float or isinstance(v, float)\n", {}),
        ("s = '0.5 float'  # float(0.5)\n", {}),
        ("from fractions import Fraction\nq = Fraction(1, 2)\n", {}),
    ],
)
def test_counts_python_float_uses(source: str, expected: dict[str, list[int]]) -> None:
    assert gate.count_floats(source) == expected


def test_the_pinned_file_passes(repo: Path) -> None:
    assert gate.main(["--repo-root", str(repo), "--base", "main"]) == 0


def test_a_new_float_fails_naming_the_file(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    _write(repo, f"{PKG}/b.py", "TIMEOUT = 30.0\n")
    _git(repo, "add", f"{PKG}/b.py")
    assert gate.main(["--repo-root", str(repo), "--base", "main"]) == 1
    assert f"NEW_FLOAT {PKG}/b.py" in capsys.readouterr().out


def test_test_files_are_outside_the_population(repo: Path) -> None:
    _write(repo, f"{PKG}/tests/test_b.py", "X = 0.5\n")
    _git(repo, "add", "-A")
    assert gate.main(["--repo-root", str(repo), "--base", "main"]) == 0


def test_a_removed_float_is_stale_until_shrunk(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    _write(repo, f"{PKG}/a.py", "def f(x: float) -> float:\n    return x\n")
    _git(repo, "add", "-A")
    assert gate.main(["--repo-root", str(repo), "--base", "main"]) == 1
    assert f"STALE_DEBT {PKG}/a.py" in capsys.readouterr().out
    assert gate.main(["--repo-root", str(repo), "--shrink"]) == 0
    assert gate.main(["--repo-root", str(repo), "--base", "main"]) == 0


def test_raising_debt_against_base_fails(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    path = repo / gate.PY_SPEC.contract_rel
    contract = json.loads(path.read_text(encoding="utf-8"))
    contract["legacy_debt"][f"{PKG}/a.py"]["float_literal"] = 2
    path.write_text(json.dumps(contract), encoding="utf-8")
    _write(repo, f"{PKG}/a.py", "def f(x: float) -> float:\n    return x * 0.5 + 0.25\n")
    _git(repo, "add", "-A")
    assert gate.main(["--repo-root", str(repo), "--base", "main"]) == 1
    assert "DEBT_WIDENED" in capsys.readouterr().out


def test_a_sealed_row_needs_its_approval_fields(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    path = repo / gate.PY_SPEC.contract_rel
    contract = json.loads(path.read_text(encoding="utf-8"))
    contract["sealed"][f"{PKG}/a.py"] = {"class": "DIAGNOSTIC_ONLY", "kinds": {"float_literal": 1}}
    contract["legacy_debt"][f"{PKG}/a.py"].pop("float_literal")
    path.write_text(json.dumps(contract), encoding="utf-8")
    assert gate.main(["--repo-root", str(repo)]) == 1
    assert f"SEALED_MALFORMED {PKG}/a.py" in capsys.readouterr().out


def test_a_moved_file_keeps_its_debt(repo: Path, capsys: pytest.CaptureFixture[str]) -> None:
    _git(repo, "mv", f"{PKG}/a.py", f"{PKG}/c.py")
    assert gate.main(["--repo-root", str(repo), "--base", "main"]) == 0
    assert f"MOVED {PKG}/a.py -> {PKG}/c.py" in capsys.readouterr().out


def test_the_repository_matches_its_contract() -> None:
    root = Path(__file__).resolve().parents[3]
    assert gate.main(["--repo-root", str(root)]) == 0


def test_fast_gate_runs_the_python_float_contract(repo: Path) -> None:
    assert pr_fast_gate.check_py_float_contract(repo, "main").status == "PASS"
    _write(repo, f"{PKG}/b.py", "RATE = 0.25\n")
    _git(repo, "add", f"{PKG}/b.py")
    result = pr_fast_gate.check_py_float_contract(repo, "main")
    assert result.status == "FAIL"
    assert any(f"NEW_FLOAT {PKG}/b.py" in line for line in result.details)
