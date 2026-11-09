"""Integration tests for Lean 4 receipt validation and replay in Python."""

import hashlib
import json
import os
from pathlib import Path

import pytest

from po.receipts import compiled_artifact_failures, verify_lean_receipt_file


def test_existing_wdp_receipts_replay() -> None:
    repo_root = Path(__file__).resolve().parents[4]
    docs_dir = repo_root / "docs"

    # Test that existing Lean receipts pass verify_lean_receipt_file
    receipt_files = [
        p for p in docs_dir.glob("*_verification.json") if p.name != "rust_kernels_verification.json"
    ]
    assert len(receipt_files) > 0

    for r_path in receipt_files:
        outcome = verify_lean_receipt_file(r_path, repo_root)
        assert outcome.is_ok is True, f"Receipt failed: {r_path.name} with {outcome.message}"


def test_olean_metadata_check_fixture(tmp_path: Path) -> None:
    """Unit fixture for the documented existence/timestamp check (not a compiled-Lean test)."""
    src_rel = "lean4/ProjectionObstruction/DualWitness/ZeroGap.lean"
    src_path = tmp_path / src_rel
    src_path.parent.mkdir(parents=True, exist_ok=True)
    src_bytes = b"theorem demo : True := True.intro\n"
    src_path.write_bytes(src_bytes)

    receipt_path = tmp_path / "docs" / "demo_verification.json"
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(
        json.dumps(
            {
                "verified": True,
                "source": src_rel,
                "source_sha256": hashlib.sha256(src_bytes).hexdigest(),
                "allowed_axioms": [],
                "dependencies": {"demo": []},
            }
        ),
        encoding="utf-8",
    )

    missing_outcome = verify_lean_receipt_file(receipt_path, tmp_path, require_olean=True)
    assert missing_outcome.is_ok is False
    assert "missing" in missing_outcome.message

    olean_path = tmp_path / ".lake" / "build" / "lib" / "lean" / "ProjectionObstruction" / "DualWitness" / "ZeroGap.olean"
    olean_path.parent.mkdir(parents=True, exist_ok=True)
    olean_path.write_bytes(b"olean")

    src_mtime = src_path.stat().st_mtime
    os.utime(olean_path, (src_mtime - 10, src_mtime - 10))
    stale_outcome = verify_lean_receipt_file(receipt_path, tmp_path, require_olean=True)
    assert stale_outcome.is_ok is False
    assert "stale" in stale_outcome.message

    os.utime(olean_path, (src_mtime + 10, src_mtime + 10))
    fresh_outcome = verify_lean_receipt_file(receipt_path, tmp_path, require_olean=True)
    assert fresh_outcome.is_ok is True


def _write_fixture_receipt(root: Path, module_rel: str, body: bytes) -> tuple[Path, Path]:
    src_path = root / "lean4" / module_rel
    src_path.parent.mkdir(parents=True, exist_ok=True)
    src_path.write_bytes(body)
    receipt = root / "docs" / (module_rel.replace("/", "_").replace(".lean", "") + "_verification.json")
    receipt.parent.mkdir(parents=True, exist_ok=True)
    receipt.write_text(
        json.dumps({
            "verified": True,
            "source": "lean4/" + module_rel,
            "source_sha256": hashlib.sha256(body).hexdigest(),
            "allowed_axioms": [],
            "dependencies": {"demo": []},
        }),
        encoding="utf-8",
    )
    olean = root / ".lake" / "build" / "lib" / "lean" / module_rel.replace(".lean", ".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    olean.write_bytes(b"olean")
    mtime = src_path.stat().st_mtime
    os.utime(olean, (mtime + 10, mtime + 10))
    return receipt, olean


def test_strict_coverage_fails_on_deleted_artifact(tmp_path: Path) -> None:
    """Recurrence: deleting one required artifact must fail, not shrink the checked set."""
    r1, _ = _write_fixture_receipt(tmp_path, "A/One.lean", b"theorem demo : True := True.intro\n")
    r2, olean2 = _write_fixture_receipt(tmp_path, "B/Two.lean", b"theorem demo : True := trivial\n")
    assert compiled_artifact_failures(tmp_path, [r1, r2]) == []

    olean2.unlink()
    failures = compiled_artifact_failures(tmp_path, [r1, r2])
    assert len(failures) == 1 and "missing" in failures[0] and r2.name in failures[0]

    olean2.parent.mkdir(parents=True, exist_ok=True)
    olean2.write_bytes(b"olean")
    src_mtime = (tmp_path / "lean4" / "B" / "Two.lean").stat().st_mtime
    os.utime(olean2, (src_mtime - 10, src_mtime - 10))
    failures = compiled_artifact_failures(tmp_path, [r1, r2])
    assert len(failures) == 1 and "stale" in failures[0]

    # Checking nothing is a failure, not a pass.
    assert compiled_artifact_failures(tmp_path, []) != []


@pytest.mark.skipif(
    os.environ.get("OMEGA_REQUIRE_LEAN_ARTIFACTS") != "1",
    reason="Strict compiled-artifact check runs in the Lean CI job after `lake build`.",
)
def test_strict_compiled_artifacts_after_lake_build() -> None:
    """Every reviewed receipt must have a present, current .olean from the real build.

    Enumerates the receipts registered in scripts/check_primitive_difference.py and
    asserts full coverage; a missing or stale artifact fails the test.
    """
    import sys

    repo_root = Path(__file__).resolve().parents[4]
    assert (repo_root / ".lake" / "build").is_dir(), "lake build output missing: run after `lake build`"
    sys.path.insert(0, str(repo_root / "scripts"))
    import check_primitive_difference as checker

    receipt_paths = [repo_root / rel for rel in checker.RECEIPTS.values()]
    assert len(receipt_paths) == len(checker.MODULES), "every registered module needs a reviewed receipt"
    failures = compiled_artifact_failures(repo_root, receipt_paths)
    assert failures == [], "\n".join(failures)
