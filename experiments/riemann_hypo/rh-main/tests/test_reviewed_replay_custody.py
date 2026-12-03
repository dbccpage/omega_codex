"""Replay corrected outputs independently; file bindings alone prove no execution."""
from __future__ import annotations
import hashlib
from importlib.metadata import version
import json
import os
import platform
from pathlib import Path
import shutil
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
BINDINGS = ROOT / "evidence/reviewed_replay_bindings.json"
PACKETS = {
    42: "RH-CONTINUUM-PRICE", 44: "RH-BARRIER-G1-G7",
    45: "RH-PATH-A-M4", 46: "RH-PATH-A-ARITH",
    47: "RH-CONTINUUM-PRICE", 48: "EC-DENSITY-C2",
    49: "RH-SQUARE-TO-SLICE", 50: "RH-ANALYTIC-WN",
    51: "RH-CERT-LADDER", 52: "RH-BRIDGE-THEOREM",
    53: "RH-BRIDGE-THEOREM",
}


def _snapshot_environment():
    # These controls are imposed on each subprocess below, not inferred from
    # an ambient BLAS configuration. This is no cross-BLAS invariance claim.
    return {
        "python": sys.version.split()[0],
        "platform": sys.platform,
        "machine": platform.machine(),
        "packages": {name: version(name) for name in ("numpy", "scipy", "mpmath")},
        "threads": {
            "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1", "MKL_NUM_THREADS": "1",
        },
        "PYTHONHASHSEED": "0",
    }


def _validate_environment_schema(environment):
    assert isinstance(environment, dict), "missing replay_environment object"
    for key in ("python", "platform", "machine"):
        assert isinstance(environment.get(key), str) and environment[key], f"invalid {key}"
    packages = environment.get("packages")
    assert isinstance(packages, dict) and set(packages) == {"numpy", "scipy", "mpmath"}
    assert all(isinstance(value, str) and value for value in packages.values())
    assert environment.get("threads") == {
        "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1", "MKL_NUM_THREADS": "1",
    }
    assert environment.get("PYTHONHASHSEED") == "0"


def _require_snapshot_environment(expected):
    _validate_environment_schema(expected)
    current = _snapshot_environment()
    differences = [
        f"{key}: recorded={expected[key]!r}, current={current[key]!r}"
        for key in current if expected[key] != current[key]
    ]
    if differences:
        pytest.skip(
            "Byte snapshot is scoped to its recorded runtime; numerical semantic "
            "regressions remain active. " + "; ".join(differences)
        )


def test_recorded_replay_environment_has_required_schema():
    bindings = json.loads(BINDINGS.read_text())
    _validate_environment_schema(bindings.get("replay_environment"))


@pytest.mark.parametrize("key", ["python", "packages", "threads", "PYTHONHASHSEED"])
def test_missing_replay_environment_field_fails_schema_instead_of_skipping(key):
    environment = _snapshot_environment()
    environment.pop(key)
    with pytest.raises(AssertionError):
        _require_snapshot_environment(environment)


def test_runtime_mismatch_is_an_explicit_snapshot_skip_not_a_pass():
    environment = _snapshot_environment()
    environment["python"] = "different-runtime"
    with pytest.raises(pytest.skip.Exception, match="recorded runtime.*python"):
        _require_snapshot_environment(environment)


def test_matching_runtime_keeps_byte_replay_enabled():
    _require_snapshot_environment(_snapshot_environment())


def _production_paths(root):
    return {p.relative_to(root).as_posix() for folder in ("experiments", "src", "omega_integrity")
            for p in (root / folder).rglob("*.py")} | {"rh_execute.py", "rh_program.py"}


def _verify_bindings(root, bindings):
    assert bindings["evidence_class"] == "FILE_BINDINGS_NOT_EXECUTION_RECEIPT"
    assert bindings["source_sha256_lf"]
    assert set(bindings["source_sha256_lf"]) == _production_paths(root)
    actual_outputs = {p.relative_to(root).as_posix()
                      for p in (root / "evidence/reviewed").glob("exp_*_result.json")}
    assert bindings["output_sha256"]
    assert set(bindings["output_sha256"]) == actual_outputs
    for rel, expected in bindings["source_sha256_lf"].items():
        source = (root / rel).read_bytes().replace(b"\r\n", b"\n")
        assert hashlib.sha256(source).hexdigest() == expected, f"SOURCE_DRIFT: {rel}"
    for rel, expected in bindings["output_sha256"].items():
        assert hashlib.sha256((root / rel).read_bytes()).hexdigest() == expected, f"OUTPUT_DRIFT: {rel}"


def test_reviewed_source_and_output_bindings_are_current():
    _verify_bindings(ROOT, json.loads(BINDINGS.read_text()))


def test_reviewed_output_tampering_is_detected_and_restored(tmp_path):
    package = tmp_path / "rh"
    shutil.copytree(ROOT, package, ignore=shutil.ignore_patterns(".lake", "__pycache__", ".pytest_cache", "tests"))
    bindings = json.loads(BINDINGS.read_text())
    path = package / next(iter(bindings["output_sha256"]))
    original = path.read_bytes()
    path.write_bytes(original + b" ")
    with pytest.raises(AssertionError, match="OUTPUT_DRIFT"):
        _verify_bindings(package, bindings)
    path.write_bytes(original)
    _verify_bindings(package, bindings)


@pytest.mark.parametrize("cycle", sorted(PACKETS))
def test_reviewed_output_replays_through_spoe(tmp_path, cycle):
    environment = json.loads(BINDINGS.read_text())["replay_environment"]
    _require_snapshot_environment(environment)
    package = tmp_path / "rh"
    shutil.copytree(ROOT, package, ignore=shutil.ignore_patterns(".lake", "__pycache__", ".pytest_cache", "tests"))
    scripts = list((package / "experiments").glob(f"exp_c{cycle:03d}_*.py"))
    assert len(scripts) == 1
    output_name = scripts[0].stem + "_result.json"
    target = package / "evidence/reviewed" / output_name
    expected = (ROOT / "evidence/reviewed" / output_name).read_bytes()
    historical = {p.name: p.read_bytes() for p in (package / "experiments").glob("*_result.json")}
    target.unlink()
    env = dict(os.environ, PYTHONPATH=str(package),
               PYTHONHASHSEED=environment["PYTHONHASHSEED"], **environment["threads"])
    proc = subprocess.run([sys.executable, str(package / "rh_execute.py"),
                           str(scripts[0]), "--packet", PACKETS[cycle]],
                          cwd=package, env=env, capture_output=True, text=True, timeout=180)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert target.read_bytes() == expected, f"REPLAY_MISMATCH: {output_name}"
    assert historical == {p.name: p.read_bytes() for p in (package / "experiments").glob("*_result.json")}
