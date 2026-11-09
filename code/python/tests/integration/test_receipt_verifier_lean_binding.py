"""Lean-bound receipt verification against the pinned toolchain (Lean CI job only).

Runs when OMEGA_REQUIRE_LEAN_ARTIFACTS=1, after `lake build`. Shows that the Python
receipt layer reports `theorems_verified` only on evidence from Lean itself.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

import pytest

from wdp.standalone_calculi import verify_lean_receipt_json

pytestmark = pytest.mark.skipif(
    os.environ.get("OMEGA_REQUIRE_LEAN_ARTIFACTS") != "1",
    reason="Needs the pinned Lean toolchain; runs in the Lean CI job.",
)

REPO_ROOT = Path(__file__).resolve().parents[4]


def _checker():
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    import check_primitive_difference as checker

    return checker


@pytest.mark.parametrize("module", ["OmegaCodex.Core", "OmegaCodex.Recovery", "OmegaCodex.Bridge"])
def test_reviewed_receipt_is_lean_checked(module: str) -> None:
    checker = _checker()
    res = verify_lean_receipt_json(REPO_ROOT / checker.RECEIPTS[module], repo_root=REPO_ROOT,
                                   lean_checker=checker.check)
    assert res.is_ok, res
    assert res.value.evidence == "lean_checked"
    assert len(res.value.theorems_verified) > 0


def test_ill_typed_source_with_matching_hash_is_refused_by_lean(tmp_path: Path) -> None:
    src_rel = "lean4/Probe/Fake.lean"
    src = tmp_path / src_rel
    src.parent.mkdir(parents=True)
    src.write_text("namespace Fake\ntheorem noProof : False := True.intro\nend Fake\n", encoding="utf-8")
    receipt = tmp_path / "fake_verification.json"
    receipt.write_text(json.dumps({
        "verified": True, "source": src_rel,
        "source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
        "theorems_checked": 1, "allowed_axioms": [], "dependencies": {"Fake.noProof": []},
    }), encoding="utf-8")

    def lean_file(module: str) -> dict:
        path = tmp_path / "lean4" / (module.replace(".", "/") + ".lean")
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=REPO_ROOT,
                             capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError(run.stdout + run.stderr)
        raise AssertionError("Lean accepted an ill-typed proof")

    res = verify_lean_receipt_json(receipt, repo_root=tmp_path, lean_checker=lean_file)
    assert not res.is_ok
    assert "Lean check failed" in res.message and "type mismatch" in res.message.lower()
