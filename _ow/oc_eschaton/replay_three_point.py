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
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

OC_ESCHATON_DIR = Path(__file__).resolve().parent
REPO_ROOT = OC_ESCHATON_DIR.parent.parent.resolve()
REPLAY_CONFIG_DIR = OC_ESCHATON_DIR / "replay"
VERIFICATION_DIR = OC_ESCHATON_DIR / "verification"
HISTORICAL_RECEIPT_PATH = VERIFICATION_DIR / "lean_verification_receipt.json"
DEFAULT_REPLAY_RECEIPT_PATH = VERIFICATION_DIR / "lean_replay_receipt.json"
STAGE_OWNER_MARKER = ".oc_eschaton_replay_stage"
STAGE_OWNER_CONTENT = "owned_by=_ow/oc_eschaton/replay_three_point.py\n"
PROTECTED_REPO_DIRS = (
    "_ow",
    "lean4",
    "code",
    "dag",
    "education",
    "apps",
    "experiments",
    "fugu",
    ".git",
    ".agents",
    ".github",
    ".circleci",
)
LEAN_VERSION_RE = re.compile(r"^Lean \(version (?P<semver>\d+\.\d+\.\d+)(?:,\s*(?P<detail>[^)]+))?\)\Z")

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


def parse_and_check_lean_version(version_output: str) -> tuple[str, str, str]:
    """Parse `lean --version` strictly and require exact semver 4.33.0."""
    lines = [ln.strip() for ln in version_output.splitlines() if ln.strip()]
    if not lines:
        raise AssertionError("`lean --version` returned empty output.")
    first_line = lines[0]
    match = LEAN_VERSION_RE.match(first_line)
    if match is None or match.group("semver") != "4.33.0":
        raise AssertionError(f"Expected exact Lean 4.33.0 version header, got: {first_line!r}")
    return first_line, match.group("semver"), (match.group("detail") or "")


def validate_stage_dir(stage_root: Path) -> Path:
    """Refuse unsafe or non-owned staging destinations before any write occurs."""
    resolved = stage_root.resolve()
    if resolved == REPO_ROOT or resolved in REPO_ROOT.parents or REPO_ROOT in resolved.parents:
        raise ValueError(
            f"Refusing to stage replay files into, above, or inside repository root: {resolved}"
        )
    for name in PROTECTED_REPO_DIRS:
        protected = (REPO_ROOT / name).resolve()
        if resolved == protected or protected in resolved.parents or resolved in protected.parents:
            raise ValueError(f"Refusing to stage replay files into protected repository path: {resolved}")
    if resolved.exists():
        if not resolved.is_dir():
            raise ValueError(f"Staging path exists and is not a directory: {resolved}")
        entries = list(resolved.iterdir())
        marker = resolved / STAGE_OWNER_MARKER
        marker_ok = marker.is_file() and marker.read_text(encoding="utf-8", errors="replace") == STAGE_OWNER_CONTENT
        if entries and not marker_ok:
            raise ValueError(
                f"Refusing to write into non-empty staging directory without valid ownership marker "
                f"({STAGE_OWNER_MARKER}): {resolved}"
            )
    return resolved


def resolve_receipt_modes(write_arg: str | None, verify_arg: str | None) -> tuple[Path | None, Path | None]:
    """Separate receipt recording from verification and reject identical resolved paths."""
    if write_arg is None and verify_arg is None:
        return None, DEFAULT_REPLAY_RECEIPT_PATH.resolve()
    write_path = Path(write_arg).resolve() if write_arg else None
    verify_path = Path(verify_arg).resolve() if verify_arg else None
    if write_path is not None and verify_path is not None and write_path == verify_path:
        raise ValueError(f"--write-receipt and --verify-receipt cannot resolve to the same file: {write_path}")
    return write_path, verify_path


def run_replay(lake_bin: Path, stage_root: Path) -> tuple[dict[str, object], dict[str, object]]:
    stage_root = validate_stage_dir(stage_root)
    stage_root.mkdir(parents=True, exist_ok=True)
    (stage_root / STAGE_OWNER_MARKER).write_text(STAGE_OWNER_CONTENT, encoding="utf-8", newline="\n")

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
    observed_line, semver, detail = parse_and_check_lean_version(version_proc.stdout)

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

    comparison_receipt: dict[str, object] = {
        "schema": "oc_eschaton_lean_replay_receipt_v1",
        "status": "PASS",
        "source_repo": "dbccpage/19L57G1",
        "source_revision": "f7bc4af97ed616c9f03c791dc038ae65146bd9ff",
        "replay_procedure": "python _ow/oc_eschaton/replay_three_point.py",
        "lean_toolchain": "leanprover/lean4:v4.33.0",
        "lean_version_header": f"Lean (version {semver})",
        "build_command": "lake build --rehash Derivation.ThreePointMapInvalidation",
        "build_exit_code": build_proc.returncode,
        "audit_command": "lake env lean Derivation/AuditThreePoint.lean",
        "audit_exit_code": audit_proc.returncode,
        "axiom_audit_lines": axiom_lines,
        "committed_inputs_sha256_lf": committed_sha256_lf,
        "staged_sandbox_sha256": staged_sha256,
        "historical_receipt_preserved": "_ow/oc_eschaton/verification/lean_verification_receipt.json",
    }
    rendered_comparison = json.dumps(comparison_receipt, indent=2, sort_keys=False) + "\n"
    execution_evidence: dict[str, object] = {
        "schema": "oc_eschaton_lean_execution_evidence_v1",
        "status": "PASS",
        "observed_lean_version": observed_line,
        "parsed_lean_semver": semver,
        "parsed_lean_target_detail": detail,
        "build_command": "lake build --rehash Derivation.ThreePointMapInvalidation",
        "build_exit_code": build_proc.returncode,
        "audit_command": "lake env lean Derivation/AuditThreePoint.lean",
        "audit_exit_code": audit_proc.returncode,
        "axiom_audit_lines": axiom_lines,
        "comparison_receipt_sha256_lf": sha256_bytes(rendered_comparison.encode("utf-8")),
    }
    return comparison_receipt, execution_evidence


def verify_receipt_data(actual_receipt: dict[str, object], expected_receipt: dict[str, object], verify_path: Path) -> None:
    if expected_receipt != actual_receipt:
        rendered = json.dumps(actual_receipt, indent=2, sort_keys=False) + "\n"
        raise AssertionError(
            f"Replay receipt mismatch against {verify_path}.\nExpected:\n"
            f"{json.dumps(expected_receipt, indent=2)}\nActual:\n{rendered}"
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=None, help="Explicit path to Lean v4.33.0 lake executable.")
    parser.add_argument(
        "--stage-dir",
        default=None,
        help="Optional empty or tool-owned directory outside repo for staged replay workspace.",
    )
    parser.add_argument(
        "--write-receipt",
        default=None,
        help="Record the platform-independent comparison receipt JSON to this path (disables default auto-verify unless --verify-receipt is separately provided).",
    )
    parser.add_argument(
        "--verify-receipt",
        default=None,
        help="Compare against this existing receipt JSON (defaults to verification/lean_replay_receipt.json when --write-receipt is omitted).",
    )
    parser.add_argument(
        "--write-evidence",
        default=None,
        help="Optional path to record host execution evidence including observed `lean --version`.",
    )
    args = parser.parse_args(argv)

    write_path, verify_path = resolve_receipt_modes(args.write_receipt, args.verify_receipt)
    stage_override = validate_stage_dir(Path(args.stage_dir)) if args.stage_dir else None

    expected_before: dict[str, object] | None = None
    if verify_path is not None:
        if not verify_path.is_file():
            raise FileNotFoundError(
                f"Expected replay receipt not found at {verify_path}; pass --write-receipt to record a new receipt."
            )
        expected_before = json.loads(verify_path.read_text(encoding="utf-8"))

    verify_historical_receipt()
    lake_bin = resolve_lake_binary(args.lake)

    if stage_override is not None:
        receipt, evidence = run_replay(lake_bin, stage_override)
    else:
        with tempfile.TemporaryDirectory(prefix="oc_eschaton_replay_") as tmp:
            receipt, evidence = run_replay(lake_bin, Path(tmp))

    print(f"OBSERVED_LEAN_VERSION={evidence['observed_lean_version']}")
    rendered = json.dumps(receipt, indent=2, sort_keys=False) + "\n"

    if verify_path is not None and expected_before is not None:
        verify_receipt_data(receipt, expected_before, verify_path)
        print(f"MATCHED_EXISTING_RECEIPT={verify_path}")

    if write_path is not None:
        write_path.parent.mkdir(parents=True, exist_ok=True)
        write_path.write_text(rendered, encoding="utf-8", newline="\n")
        print(f"RECORDED_NEW_RECEIPT={write_path}")

    if args.write_evidence:
        evidence_path = Path(args.write_evidence)
        evidence_path.parent.mkdir(parents=True, exist_ok=True)
        evidence_path.write_text(json.dumps(evidence, indent=2, sort_keys=False) + "\n", encoding="utf-8", newline="\n")
        print(f"RECORDED_EXECUTION_EVIDENCE={evidence_path}")

    print("REPLAY_STATUS=PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
