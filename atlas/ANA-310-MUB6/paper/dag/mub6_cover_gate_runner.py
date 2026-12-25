"""Harness for MUB(6) Operadic Gate Verification: Torus Covers & Conjecture 2 Laurent Identities.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path
import subprocess

MUB6_DIR = Path(__file__).resolve().parent
# Relocated 2026-12-25 from omega_engine_woland/tests/mub6/ to
# atlas/ANA-310-MUB6/paper/dag/; the repo root is MUB6_DIR.parents[3]
# (paper, ANA-310-MUB6, atlas, repo root).
REPO_ROOT = MUB6_DIR.parents[3]


def run_mub6_cover_gate() -> dict[str, object]:
    """Executes the sovereign compiled Rust MUB(6) cover gate test suite."""
    manifest_path = REPO_ROOT / "code" / "rust" / "math" / "mub" / "Cargo.toml"
    cmd = [
        "cargo",
        "test",
        "--manifest-path",
        str(manifest_path),
        "-p",
        "omega_mub",
        "--lib",
        "mub6_szollosi_t5_cover",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    passed = (res.returncode == 0) and ("test result: ok." in res.stdout)
    return {
        "status": "PASS" if passed else "FAIL",
        "returncode": res.returncode,
        "raw_stdout": res.stdout,
        "raw_stderr": res.stderr,
    }


def run_mub6_conj2_gate() -> dict[str, object]:
    """Executes the sovereign compiled Rust MUB(6) Conjecture 2 Laurent identities test suite on actual MU triples."""
    manifest_path = REPO_ROOT / "code" / "rust" / "math" / "mub" / "Cargo.toml"
    cmd = [
        "cargo",
        "test",
        "--manifest-path",
        str(manifest_path),
        "-p",
        "omega_mub",
        "--lib",
        "mub6_matolcsi_weiner_conj2",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    passed = (res.returncode == 0) and ("test result: ok." in res.stdout)
    return {
        "status": "PASS" if passed else "FAIL",
        "returncode": res.returncode,
        "raw_stdout": res.stdout,
        "raw_stderr": res.stderr,
    }


def run_mub6_gate() -> dict[str, object]:
    """Runs all MUB(6) gate verifiers and aggregates results."""
    cover_res = run_mub6_cover_gate()
    conj2_res = run_mub6_conj2_gate()
    all_pass = cover_res["status"] == "PASS" and conj2_res["status"] == "PASS"
    return {
        "status": "PASS" if all_pass else "FAIL",
        "cover_gate": cover_res,
        "conj2_gate": conj2_res,
    }


if __name__ == "__main__":
    result = run_mub6_gate()
    print(json.dumps(result, indent=2))

