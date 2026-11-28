"""Reproducible Lean 4.33.0 replay and axiom audit for _ow/oc_eschaton/ThreePointMapInvalidation.lean.

Stages the committed sandbox Lake configuration (_ow/oc_eschaton/replay/) together with
DiffInterface.lean, ThreePointMapInvalidation.lean, and verification/AuditThreePoint.lean
into an ephemeral workspace, runs:

    lake build --rehash Derivation.ThreePointMapInvalidation
    lake env lean Derivation/AuditThreePoint.lean

and verifies both the preserved historical receipt (verification/lean_verification_receipt.json)
and the reproducible replay receipt (verification/lean_replay_receipt.json).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

OC_ESCHATON_DIR = Path(__file__).resolve().parent
REPLAY_CONFIG_DIR = OC_ESCHATON_DIR / "replay"
VERIFICATION_DIR = OC_ESCHATON_DIR / "verification"
HISTORICAL_RECEIPT_PATH = VERIFICATION_DIR / "lean_verification_receipt.json"
DEFAULT_REPLAY_RECEIPT_PATH = VERIFICATION_DIR / "lean_replay_receipt.json"

EXPECTED_AXIOM_LINES = [
    "'DiffInterface.ClosureStep.preservesMaps_iff_exists_stageMaps' does not depend on any axioms",
    "'DiffInterface.ThreePoint.no_active_after' depends on axioms: [propext]",
    "'DiffInterface.ThreePoint.g_zero_pres_counterexample' depends on axioms: [propext]",
    "'DiffInterface.ThreePoint.not_preservesMaps' depends on axioms: [propext]",
    "'DiffInterface.ThreePoint.no_same_list_stageMaps' depends on axioms: [propext]",
    "'DiffInterface.ThreePoint.eq_of_preserves_g_and_separates' depends on axioms: [propext, Quot.sound]",
]

STAGED_SOURCES = {
    "replay/lean-toolchain": ("lean-toolchain", REPLAY_CONFIG_DIR / "lean-toolchain"),
    "replay/lakefile.toml": ("lakefile.toml", REPLAY_CONFIG_DIR / "lakefile.toml"),
    "DiffInterface.lean": ("Derivation/DiffInterface.lean", OC_ESCHATON_DIR / "DiffInterface.lean"),
    "ThreePointMapInvalidation.lean": (
        "Derivation/ThreePointMapInvalidation.lean",
        OC_ESCHATON_DIR / "ThreePointMapInvalidation.lean",
    ),
    "verification/AuditThreePoint.lean": (
        "Derivation/AuditThreePoint.lean",
        VERIFICATION_DIR / "AuditThreePoint.lean",
    ),
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def sha256_lf_normalized(path: Path) -> str:
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    return sha256_bytes(raw)


def sha256_crlf_normalized(path: Path) -> str:
    raw = path.read_bytes().replace(b"\r\n", b"\n").replace(b"\n", b"\r\n")
    return sha256_bytes(raw)


def sha256_variants(path: Path) -> set[str]:
    return {sha256_file(path), sha256_lf_normalized(path), sha256_crlf_normalized(path)}


def resolve_lake_binary(explicit: str | None) -> Path:
    candidates: list[Path] = []
    if explicit:
        candidates.append(Path(explicit))
    env_lake = os.environ.get("LAKE")
    if env_lake:
        candidates.append(Path(env_lake))

    exe_name = "lake.exe" if os.name == "nt" else "lake"
    toolchain_rel = Path("toolchains") / "leanprover--lean4---v4.33.0" / "bin" / exe_name

    elan_home = os.environ.get("ELAN_HOME")
    if elan_home:
        candidates.append(Path(elan_home) / toolchain_rel)

    repo_root = OC_ESCHATON_DIR.parent.parent
    search_roots: list[Path] = [repo_root, *repo_root.parents]

    # Support isolated git worktrees placed outside the main checkout parent directory
    if repo_root.is_dir():
        try:
            git_common = subprocess.run(
                ["git", "rev-parse", "--git-common-dir"],
                cwd=repo_root,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            if git_common.returncode == 0 and git_common.stdout.strip():
                common_dir = (repo_root / git_common.stdout.strip()).resolve()
                search_roots.extend([common_dir, *common_dir.parents])
        except OSError:
            pass

    seen_roots: set[Path] = set()
    for anc in search_roots:
        if anc in seen_roots:
            continue
        seen_roots.add(anc)
        candidates.append(anc / ".elan" / toolchain_rel)

    candidates.extend(
        [
            Path.home() / ".local" / "lean-4.33.0" / "bin" / exe_name,
            Path.home() / ".elan" / toolchain_rel,
        ]
    )
    which_lake = shutil.which("lake")
    if which_lake:
        candidates.append(Path(which_lake))

    for candidate in candidates:
        if candidate.is_file():
            return candidate.resolve()
    raise FileNotFoundError(
        "Could not locate Lean v4.33.0 `lake` executable. Pass `--lake <path>` or install `leanprover/lean4:v4.33.0` via elan."
    )


def verify_historical_receipt() -> None:
    receipt = json.loads(HISTORICAL_RECEIPT_PATH.read_text(encoding="utf-8"))
    recorded = receipt["sha256"]
    sources = {
        "lean-toolchain": REPLAY_CONFIG_DIR / "lean-toolchain",
        "Derivation/DiffInterface.lean": OC_ESCHATON_DIR / "DiffInterface.lean",
        "Derivation/ThreePointMapInvalidation.lean": OC_ESCHATON_DIR / "ThreePointMapInvalidation.lean",
        "Derivation/AuditThreePoint.lean": VERIFICATION_DIR / "AuditThreePoint.lean",
        "verification/lean_build_output.txt": VERIFICATION_DIR / "lean_build_output.txt",
    }
    for key, src_path in sources.items():
        expected = recorded[key]
        variants = sha256_variants(src_path)
        if expected not in variants:
            raise AssertionError(
                f"Historical receipt SHA-256 mismatch for {key}: expected {expected}, variants {sorted(variants)}"
            )
    if receipt["axiom_audit_lines"] != EXPECTED_AXIOM_LINES:
        raise AssertionError("Historical receipt axiom_audit_lines differ from expected census.")


def run_replay(lake_bin: Path, stage_root: Path) -> dict[str, object]:
    for _, (rel_dest, src_path) in STAGED_SOURCES.items():
        if not src_path.is_file():
            raise FileNotFoundError(f"Missing required source file: {src_path}")
        dest = stage_root / rel_dest
        dest.parent.mkdir(parents=True, exist_ok=True)
        # Write LF-normalized text in the staged sandbox so configuration digests are platform-independent.
        normalized = src_path.read_bytes().replace(b"\r\n", b"\n")
        dest.write_bytes(normalized)

    env = os.environ.copy()
    toolchain_bin = str(lake_bin.parent)
    env["PATH"] = toolchain_bin + os.pathsep + env.get("PATH", "")

    lean_exe = lake_bin.parent / ("lean.exe" if os.name == "nt" else "lean")
    version_proc = subprocess.run(
        [str(lean_exe), "--version"],
        cwd=stage_root,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if version_proc.returncode != 0:
        raise RuntimeError(f"`lean --version` failed ({version_proc.returncode}): {version_proc.stderr}")
    lean_version_line = version_proc.stdout.strip().splitlines()[0]
    if "4.33.0" not in lean_version_line:
        raise AssertionError(f"Expected Lean 4.33.0 toolchain, got: {lean_version_line}")

    build_cmd = [str(lake_bin), "build", "--rehash", "Derivation.ThreePointMapInvalidation"]
    build_proc = subprocess.run(
        build_cmd,
        cwd=stage_root,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if build_proc.returncode != 0:
        raise RuntimeError(
            f"`lake build` failed with exit code {build_proc.returncode}:\nSTDOUT:\n{build_proc.stdout}\nSTDERR:\n{build_proc.stderr}"
        )

    audit_cmd = [str(lake_bin), "env", "lean", "Derivation/AuditThreePoint.lean"]
    audit_proc = subprocess.run(
        audit_cmd,
        cwd=stage_root,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if audit_proc.returncode != 0:
        raise RuntimeError(
            f"`lake env lean Derivation/AuditThreePoint.lean` failed with exit code {audit_proc.returncode}:\nSTDOUT:\n{audit_proc.stdout}\nSTDERR:\n{audit_proc.stderr}"
        )

    axiom_lines = [line.strip() for line in audit_proc.stdout.splitlines() if line.strip()]
    if axiom_lines != EXPECTED_AXIOM_LINES:
        raise AssertionError(f"Unexpected axiom audit output:\nExpected: {EXPECTED_AXIOM_LINES}\nActual:   {axiom_lines}")
    for line in axiom_lines:
        if "sorryAx" in line:
            raise AssertionError(f"Forbidden sorryAx detected: {line}")

    committed_sha256_lf = {
        rel_repo_key: sha256_lf_normalized(src_path)
        for rel_repo_key, (_, src_path) in STAGED_SOURCES.items()
    }
    staged_sha256 = {
        staged_rel: sha256_file(stage_root / staged_rel)
        for _, (staged_rel, _) in STAGED_SOURCES.items()
    }

    return {
        "schema": "oc_eschaton_lean_replay_receipt_v1",
        "status": "PASS",
        "source_repo": "dbccpage/19L57G1",
        "source_revision": "f7bc4af97ed616c9f03c791dc038ae65146bd9ff",
        "replay_procedure": "python _ow/oc_eschaton/replay_three_point.py",
        "lean_toolchain": "leanprover/lean4:v4.33.0",
        "lean_version_header": "Lean (version 4.33.0)",
        "build_command": "lake build --rehash Derivation.ThreePointMapInvalidation",
        "build_exit_code": build_proc.returncode,
        "audit_command": "lake env lean Derivation/AuditThreePoint.lean",
        "audit_exit_code": audit_proc.returncode,
        "axiom_audit_lines": axiom_lines,
        "committed_inputs_sha256_lf": committed_sha256_lf,
        "staged_sandbox_sha256": staged_sha256,
        "historical_receipt_preserved": "_ow/oc_eschaton/verification/lean_verification_receipt.json",
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=None, help="Explicit path to Lean v4.33.0 lake executable.")
    parser.add_argument(
        "--stage-dir",
        default=None,
        help="Optional directory for staged replay workspace (defaults to an ephemeral temp directory).",
    )
    parser.add_argument(
        "--write-receipt",
        default=None,
        help="Write the deterministic replay receipt JSON to this path.",
    )
    parser.add_argument(
        "--verify-receipt",
        default=str(DEFAULT_REPLAY_RECEIPT_PATH),
        help="Verify that the replay matches this committed receipt JSON.",
    )
    args = parser.parse_args(argv)

    verify_historical_receipt()
    lake_bin = resolve_lake_binary(args.lake)

    if args.stage_dir:
        stage_path = Path(args.stage_dir).resolve()
        stage_path.mkdir(parents=True, exist_ok=True)
        receipt = run_replay(lake_bin, stage_path)
    else:
        with tempfile.TemporaryDirectory(prefix="oc_eschaton_replay_") as tmp:
            receipt = run_replay(lake_bin, Path(tmp))

    rendered = json.dumps(receipt, indent=2, sort_keys=False) + "\n"

    if args.write_receipt:
        out_path = Path(args.write_receipt)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8", newline="\n")
        print(f"Wrote replay receipt: {out_path}")

    verify_path = Path(args.verify_receipt) if args.verify_receipt else None
    if verify_path and verify_path.is_file():
        expected = json.loads(verify_path.read_text(encoding="utf-8"))
        if expected != receipt:
            raise AssertionError(
                f"Replay receipt mismatch against {verify_path}.\nExpected:\n{json.dumps(expected, indent=2)}\nActual:\n{rendered}"
            )
        print(f"Verified replay receipt: {verify_path}")
    elif not args.write_receipt and verify_path:
        raise FileNotFoundError(f"Replay receipt not found at {verify_path}; run with --write-receipt first.")

    print("REPLAY_STATUS=PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
