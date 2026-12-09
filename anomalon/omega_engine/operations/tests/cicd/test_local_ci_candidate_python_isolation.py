"""Candidate startup code must not run inside a trusted local-CI Python gate."""

from __future__ import annotations

import shutil
import sys
from pathlib import Path

from anomalon.omega_engine.operations.infrastructure.cicd.local_ci_execution import (
    _isolate_python_batch,
    _run_bounded_process,
)

ROOT = Path(__file__).resolve().parents[3]
_CARGO_SCRIPT = "anomalon/omega_engine/operations/use_cases/cicd/cargo_impacted_crate_tests.py"
_HOST_MARKER = "HOST_TOOLS_EXECUTED"
_SITE_MARKER = "SITECUSTOMIZE_EXECUTED"


def _marker_script(name: str, code: int) -> str:
    return (
        "from pathlib import Path\n"
        f"Path({name!r}).write_text('executed')\n"
        f"raise SystemExit({code})\n"
    )


def _plant_candidate(candidate: Path) -> None:
    script = candidate.joinpath(*_CARGO_SCRIPT.split("/"))
    script.parent.mkdir(parents=True)
    shutil.copyfile(ROOT / _CARGO_SCRIPT, script)
    hostile = _marker_script(_HOST_MARKER, 86)
    (script.parent / "host_tools.py").write_text(hostile, encoding="utf-8")
    (candidate / "host_tools.py").write_text(hostile, encoding="utf-8")
    (candidate / "sitecustomize.py").write_text(
        _marker_script(_SITE_MARKER, 87), encoding="utf-8"
    )


def test_candidate_root_sitecustomize_does_not_run_for_module_gate(tmp_path: Path) -> None:
    candidate = tmp_path / "candidate"
    candidate.mkdir()
    (candidate / "sitecustomize.py").write_text(
        _marker_script(_SITE_MARKER, 87), encoding="utf-8"
    )
    batch = _isolate_python_batch(
        [
            sys.executable,
            "-B",
            "-m",
            "anomalon.omega_engine.operations.entrypoints.local_ci",
            "--help",
        ]
    )
    result = _run_bounded_process(batch, cwd=candidate, timeout=60)
    assert result.returncode == 0, (result.returncode, result.stderr)
    assert b"--expected-head" in result.stdout
    assert not (candidate / _SITE_MARKER).exists()


def test_candidate_host_tools_and_sitecustomize_do_not_run_for_script_gate(
    tmp_path: Path,
) -> None:
    candidate = tmp_path / "candidate"
    _plant_candidate(candidate)
    batch = _isolate_python_batch(
        [sys.executable, "-B", _CARGO_SCRIPT, "--help"]
    )
    assert "-I" in batch
    assert "-S" not in batch
    result = _run_bounded_process(batch, cwd=candidate, timeout=60)
    assert result.returncode == 0, (result.returncode, result.stderr, result.stdout)
    assert b"usage:" in result.stdout.lower()
    assert not (candidate / _HOST_MARKER).exists()
    assert not (candidate / _SITE_MARKER).exists()
