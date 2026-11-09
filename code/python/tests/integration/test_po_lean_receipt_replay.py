"""Integration tests for Lean 4 receipt validation and replay in Python."""

import hashlib
import json
import os
from pathlib import Path

from po.receipts import verify_lean_receipt_file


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


def test_existing_receipts_replay_with_olean_verification(tmp_path: Path) -> None:
    # 1. Deterministic fixture verification of require_olean=True (missing, stale, fresh)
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

    # 2. If .lake/build exists in the workspace, verify receipts whose .olean artifacts are present and current
    repo_root = Path(__file__).resolve().parents[4]
    if not (repo_root / ".lake" / "build").is_dir():
        return

    docs_dir = repo_root / "docs"
    for r_path in docs_dir.glob("*_verification.json"):
        if r_path.name == "rust_kernels_verification.json":
            continue
        data = json.loads(r_path.read_text(encoding="utf-8"))
        rel = Path(data["source"])
        rel_under_lean = rel.relative_to("lean4") if rel.parts and rel.parts[0] == "lean4" else rel
        cand1 = repo_root / ".lake" / "build" / "lib" / "lean" / rel_under_lean.with_suffix(".olean")
        cand2 = repo_root / ".lake" / "build" / "lib" / rel_under_lean.with_suffix(".olean")
        olean_cand = cand1 if cand1.is_file() else cand2
        src_cand = repo_root / rel
        if olean_cand.is_file() and olean_cand.stat().st_mtime >= src_cand.stat().st_mtime:
            outcome = verify_lean_receipt_file(r_path, repo_root, require_olean=True)
            assert outcome.is_ok is True, f"Receipt failed with olean verification: {r_path.name} -> {outcome.message}"
