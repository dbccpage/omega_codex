"""Regression tests for the input binding of evidence/classical_action_wave/verify.py.

AuthorityEffect: None. The Lean compiler and the SymPy check are replaced by stubs; the tests only
exercise how verify.py binds its receipt to the bytes it actually executed.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import sys

import pytest

VERIFY_PATH = Path(__file__).resolve().parents[1] / "verify.py"
THEOREMS = ("residual_identity schrodinger_iff_amplitude_flat residual_under_classical_equations "
            "residual_identity3 schrodinger_iff_amplitude_harmonic3 residual_add residual_sum "
            "branch_sum_solves branch_sum_solves_iff").split()
LEAN_OK = "".join(f"'ClassicalActionWave.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                  for n in THEOREMS)


def load(tmp: Path):
    spec = importlib.util.spec_from_file_location("caw_verify_under_test", VERIFY_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    files = {"fm/lean/Math/Analysis/ClassicalActionWave.lean": "theorem original : True := trivial\n",
             "lean4/lean-toolchain": "leanprover/lean4:v4.35.0\n", "lean4/lakefile.lean": "-- lake\n",
             "evidence/classical_action_wave/checks/classical_action_wave_check.py": "print('stub')\n",
             "evidence/classical_action_wave/verify.py": "# stub\n", "bin/lean": "stub\n"}
    for rel, text in files.items():
        (tmp / rel).parent.mkdir(parents=True, exist_ok=True)
        (tmp / rel).write_text(text, encoding="utf-8")
    (tmp / "evidence/lean_receipts").mkdir(parents=True)
    module.ROOT, module.HERE = tmp, tmp / "evidence/classical_action_wave"
    module.LEAN_SOURCE = tmp / "fm/lean/Math/Analysis/ClassicalActionWave.lean"
    module.CHECK = module.HERE / "checks/classical_action_wave_check.py"
    module.VERIFY = module.HERE / "verify.py"
    module.REPLAY = tmp / "evidence/lean_receipts/classical_action_wave_lean_replay.json"
    module.RECEIPT = module.HERE / "verification.json"
    return module


def stub_run(module, tmp: Path, on_lean=None, lean_exit: int = 0,
             version: str = "Lean (version 4.35.0, x86_64-unknown-linux-gnu, Release)", lean_stderr: str = ""):
    def run(command, cwd=None):
        cwd = Path(cwd) if cwd is not None else tmp
        out = ""
        if command[-1] == "ClassicalActionWave.lean":
            if on_lean:
                on_lean(cwd)
            out = LEAN_OK
        elif command[-1] == "--version":
            out = version
        elif command[-1] == "check.py":
            out = json.dumps({"passed": True, "checks": [{"check": "stub", "passed": True}]})
        return {"command": [str(c) for c in command], "cwd": "<snapshot>",
                "exit_code": lean_exit if command[-1] == "ClassicalActionWave.lean" else 0,
                "stdout": out,
                "stderr": lean_stderr if command[-1] == "ClassicalActionWave.lean" else ""}
    module.run = run


def invoke(module, tmp: Path, monkeypatch) -> int:
    monkeypatch.setattr(sys, "argv", ["verify.py", "--lean-bin", str(tmp / "bin/lean")])
    return module.main()


def assert_withdrawn(module):
    """A refusal leaves no Lean replay receipt and a verification.json that is not a success."""
    assert not module.REPLAY.exists()
    record = json.loads(module.RECEIPT.read_text())
    assert record["scope_passed"] is False and record["current"] is False and "refused" in record


def test_working_tree_edit_after_compile_is_refused(tmp_path, monkeypatch, capsys):
    module = load(tmp_path)
    stub_run(module, tmp_path, on_lean=lambda cwd: module.LEAN_SOURCE.write_text("theorem replaced : True := trivial\n"))
    assert invoke(module, tmp_path, monkeypatch) == 2
    assert json.loads(capsys.readouterr().out)["refused"] == "SourceChangedDuringVerification"
    assert_withdrawn(module)


def test_snapshot_edit_is_refused(tmp_path, monkeypatch, capsys):
    module = load(tmp_path)
    stub_run(module, tmp_path, on_lean=lambda cwd: (cwd / "ClassicalActionWave.lean").write_text("-- changed\n"))
    assert invoke(module, tmp_path, monkeypatch) == 2
    assert "snapshot:ClassicalActionWave.lean" in json.loads(capsys.readouterr().out)["changed"]
    assert_withdrawn(module)


def test_compiler_runs_on_snapshot_not_working_tree(tmp_path, monkeypatch):
    module = load(tmp_path)
    seen = []
    stub_run(module, tmp_path, on_lean=lambda cwd: seen.append(cwd))
    assert invoke(module, tmp_path, monkeypatch) == 0
    assert seen and seen[0] != tmp_path / "lean4"


def test_unchanged_inputs_bind_receipt_to_first_read(tmp_path, monkeypatch):
    module = load(tmp_path)
    original = module.digest(module.LEAN_SOURCE.read_bytes())
    stub_run(module, tmp_path)
    assert invoke(module, tmp_path, monkeypatch) == 0
    replay = json.loads(module.REPLAY.read_text())
    rows = replay["lean_replay"]["results"]
    assert rows and all(r["sha256"] == original == r["sha256_after_build"] for r in rows)
    receipt = json.loads(module.RECEIPT.read_text())
    assert receipt["source_sha256"]["fm/lean/Math/Analysis/ClassicalActionWave.lean"] == original


def test_failed_compile_writes_no_receipt(tmp_path, monkeypatch, capsys):
    module = load(tmp_path)
    stub_run(module, tmp_path, lean_exit=1)
    assert invoke(module, tmp_path, monkeypatch) == 1
    assert json.loads(capsys.readouterr().out)["refused"] == "VerificationFailed"
    assert_withdrawn(module)


def test_mismatched_compiler_version_is_refused_before_compiling(tmp_path, monkeypatch, capsys):
    module = load(tmp_path)
    compiled = []
    stub_run(module, tmp_path, on_lean=compiled.append,
             version="Lean (version 4.34.0, x86_64-unknown-linux-gnu, Release)")
    assert invoke(module, tmp_path, monkeypatch) == 3
    out = json.loads(capsys.readouterr().out)
    assert out["refused"] == "ToolchainMismatch" and "4.34.0" in out["detail"]
    assert not compiled
    assert_withdrawn(module)


def test_receipt_records_executable_identity(tmp_path, monkeypatch):
    module = load(tmp_path)
    stub_run(module, tmp_path)
    assert invoke(module, tmp_path, monkeypatch) == 0
    executable = json.loads(module.RECEIPT.read_text())["lean_executable"]
    assert executable["sha256"] == module.digest((tmp_path / "bin/lean").read_bytes())
    assert executable["reported_version"].startswith("Lean (version 4.35.0")


def test_warning_on_stderr_fails_verification(tmp_path, monkeypatch, capsys):
    module = load(tmp_path)
    stub_run(module, tmp_path, lean_stderr="ClassicalActionWave.lean:3:0: warning: unused variable\n")
    assert invoke(module, tmp_path, monkeypatch) == 1
    assert json.loads(capsys.readouterr().out)["no_warnings"] is False
    assert_withdrawn(module)


def test_failure_withdraws_an_earlier_success(tmp_path, monkeypatch, capsys):
    module = load(tmp_path)
    stub_run(module, tmp_path)
    assert invoke(module, tmp_path, monkeypatch) == 0
    earlier = module.digest(module.RECEIPT.read_bytes())
    stub_run(module, tmp_path, lean_exit=1)
    assert invoke(module, tmp_path, monkeypatch) == 1
    assert_withdrawn(module)
    assert json.loads(module.RECEIPT.read_text())["withdrawn_receipt_sha256"] == earlier


def test_check_reports_current_then_stale(tmp_path, monkeypatch, capsys):
    module = load(tmp_path)
    stub_run(module, tmp_path)
    assert invoke(module, tmp_path, monkeypatch) == 0
    capsys.readouterr()
    monkeypatch.setattr(sys, "argv", ["verify.py", "--check"])
    assert module.main() == 0
    assert json.loads(capsys.readouterr().out)["current"] is True
    module.LEAN_SOURCE.write_text("theorem edited : True := trivial\n")
    assert module.main() == 1
    assert "fm/lean/Math/Analysis/ClassicalActionWave.lean changed since verification" in json.loads(capsys.readouterr().out)["problems"]


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
