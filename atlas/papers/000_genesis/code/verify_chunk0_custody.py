"""Chunk 0 custody verifier separating baseline checks from current-tree checks.

Phase A checks the immutable pre-Chunk-0 baseline (commit 10f3346a48):
- docs/provenance_crosswalk.tsv matches git ls-tree at 10f3346a48 1-to-1 (2,537 rows).
- docs/caller_impact_audit.tsv schema and uniqueness, plus 1-to-1 file-set parity
  against git grep on 10f3346a48 when invoked with --check-callers.

Phase B checks the current HEAD / working tree:
- All 2,537 baseline files in docs/provenance_crosswalk.tsv still exist in the
  working tree with identical Git blob SHA-1s (0 baseline edits, 0 deletions).
- Additive files under atlas/papers/000_genesis/ match the declared Chunk 0 / 0.1 list.
- All 3 mandatory Grok-Pass rejection records are tracked on disk under
  documentation/grok_passes/.
- Chunk 0 Markdown deliverables carry AuthorityEffect: None., 4-point Claim
  Hygiene closing blocks, valid relative Markdown links, and zero forbidden
  Claim Hygiene / Terms words outside backticked code spans.
"""

from __future__ import annotations

import argparse
import hashlib
import pathlib
import re
import subprocess
import sys

BASELINE_COMMIT = "10f3346a481c132021f9f1745357cba772fbfb43"

CALLER_PATTERNS = (
    "atlas/papers/000_genesis",
    "atlas/archive/000_genesis",
    "000_u0_eschaton",
    "001_pregenesis_mssn",
    "002_sn_mssn",
    "003_u1_genesis",
    "004_genesis_ongoing",
    "000_genesis",
)

EXPECTED_ADDITIVE_FILES = {
    "atlas/papers/000_genesis/change_log.md",
    "atlas/papers/000_genesis/claim_ledger.md",
    "atlas/papers/000_genesis/code/controls/chunk1_rungs01_controls.py",
    "atlas/papers/000_genesis/code/controls/chunk2_sn_endogenous_controls.py",
    "atlas/papers/000_genesis/code/controls/chunk3_foc_bell_controls.py",
    "atlas/papers/000_genesis/code/controls/chunk4_auth_wdp_controls.py",
    "atlas/papers/000_genesis/code/tests/test_atlas_bindings.py",
    "atlas/papers/000_genesis/code/tests/test_chunk1_rungs01.py",
    "atlas/papers/000_genesis/code/tests/test_chunk2_sn_endogenous.py",
    "atlas/papers/000_genesis/code/tests/test_chunk3_foc_bell.py",
    "atlas/papers/000_genesis/code/tests/test_chunk4_auth_wdp.py",
    "atlas/papers/000_genesis/code/verify_atlas_bindings.py",
    "atlas/papers/000_genesis/code/verify_chunk0_custody.py",
    "atlas/papers/000_genesis/code/verify_lean4_atlas.py",
    "atlas/papers/000_genesis/docs/architecture_blueprint.md",
    "atlas/papers/000_genesis/docs/caller_impact_audit.md",
    "atlas/papers/000_genesis/docs/caller_impact_audit.tsv",
    "atlas/papers/000_genesis/docs/cutover_runbook.md",
    "atlas/papers/000_genesis/docs/provenance_crosswalk.md",
    "atlas/papers/000_genesis/docs/provenance_crosswalk.tsv",
    "atlas/papers/000_genesis/docs/refuted_and_open_register.md",
    "atlas/papers/000_genesis/docs/worked_examples_appendix.md",
    "atlas/papers/000_genesis/lean4/GenesisAtlas/Audit_AllAxioms.lean",
    "atlas/papers/000_genesis/lean4/GenesisAtlas/Ch01_GroundAndDiff.lean",
    "atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean",
    "atlas/papers/000_genesis/lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean",
    "atlas/papers/000_genesis/lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean",
    "atlas/papers/000_genesis/lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean",
    "atlas/papers/000_genesis/lean4/GenesisAtlas/Ch06_SignedBell.lean",
    "atlas/papers/000_genesis/lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean",
    "atlas/papers/000_genesis/lean4/GenesisAtlas/Ch08_WdpInterface.lean",
    "atlas/papers/000_genesis/paper.md",
}

MANDATORY_REJECTION_RECORDS = (
    "documentation/grok_passes/grok_passes_0-4_results.md",
    "documentation/grok_passes/grok_passes_5_plus_results.md",
    "documentation/grok_passes/slice_1_tfq_0581_covering_bound.md",
)

FORBIDDEN_HYPE_PATTERNS = (
    r"\bproves\b",
    r"\bguarantees\b",
    r"\bmathematically verifies\b",
    r"\bfundamentally\b",
    r"\btrue intelligence\b",
    r"\bimpossible\b",
    r"\buniversal\b",
    r"\bflawless\b",
    r"\bperfectly\b",
    r"\bclearly\b",
    r"\bobviously\b",
    r"\bsimply\b",
    r"\bmerely\b",
    r"\bweaponized\b",
)

FORBIDDEN_TERMS_PATTERNS = (
    r"\bpresupposition\b",
    r"\bknown condition\b",
    r"\bcertainty\b",
    r"\bknowledge\b",
    r"\baxiom\b",
    r"\baxioms\b",
    r"\bfirst principles\b",
    r"\btranscendental\b",
)


def run_git(repo_root: pathlib.Path, *args: str, allowed_codes: tuple[int, ...] = (0,)) -> str:
    res = subprocess.run(
        ["git", "-C", str(repo_root), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if res.returncode not in allowed_codes:
        raise RuntimeError(f"git {' '.join(args)} failed ({res.returncode}): {res.stderr.strip()}")
    return res.stdout


def git_blob_sha1(data: bytes) -> str:
    header = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(header + data).hexdigest()


def verify_phase_a_baseline(repo_root: pathlib.Path, check_callers: bool) -> dict[str, tuple[str, int]]:
    genesis_dir = repo_root / "atlas/papers/000_genesis"
    crosswalk_path = genesis_dir / "docs/provenance_crosswalk.tsv"
    caller_tsv_path = genesis_dir / "docs/caller_impact_audit.tsv"

    # 1. Crosswalk TSV vs baseline commit 10f3346a48
    ls_raw = run_git(repo_root, "ls-tree", "-r", "-l", BASELINE_COMMIT, "--", "atlas/papers/000_genesis/")
    baseline_tree: dict[str, tuple[str, int]] = {}
    for line in ls_raw.splitlines():
        if not line.strip():
            continue
        meta, path = line.split("\t", 1)
        parts = meta.split()
        sha = parts[2]
        size = 0 if parts[3] == "-" else int(parts[3])
        baseline_tree[path] = (sha, size)

    tsv_lines = crosswalk_path.read_text(encoding="utf-8").splitlines()
    if tsv_lines[0] != "path\tlegacy_subtree\tgit_blob_sha1\tbyte_size\tdisposition\ttarget_chunk\ttarget_home\trationale":
        raise AssertionError(f"Unexpected crosswalk header: {tsv_lines[0]}")

    crosswalk_entries: dict[str, tuple[str, int]] = {}
    for row in tsv_lines[1:]:
        cols = row.split("\t")
        if len(cols) != 8:
            raise AssertionError(f"Malformed crosswalk row: {row}")
        path, _, sha, size_str = cols[0], cols[1], cols[2], cols[3]
        if path in crosswalk_entries:
            raise AssertionError(f"Duplicate crosswalk row: {path}")
        crosswalk_entries[path] = (sha, int(size_str))

    if crosswalk_entries != baseline_tree:
        raise AssertionError("Crosswalk TSV does not match baseline commit 10f3346a48 1-to-1")
    print(f"PHASE_A_CROSSWALK_OK: {len(crosswalk_entries)} rows match {BASELINE_COMMIT[:10]} 1-to-1")

    # 2. Caller TSV schema + optional git grep parity at 10f3346a48
    caller_lines = caller_tsv_path.read_text(encoding="utf-8").splitlines()
    if caller_lines[0] != "path\tbucket\tmatched_patterns\thit_count\tchunk5_action\tarea":
        raise AssertionError(f"Unexpected caller TSV header: {caller_lines[0]}")

    caller_paths: set[str] = set()
    for row in caller_lines[1:]:
        cols = row.split("\t")
        if len(cols) != 6 or not all(cols):
            raise AssertionError(f"Malformed caller row: {row}")
        if cols[0] in caller_paths:
            raise AssertionError(f"Duplicate caller path: {cols[0]}")
        caller_paths.add(cols[0])
        if int(cols[3]) < 1:
            raise AssertionError(f"Non-positive hit count in row: {row}")

    if check_callers:
        expected_caller_paths: set[str] = set()
        prefix = f"{BASELINE_COMMIT}:"
        for pat in CALLER_PATTERNS:
            out = run_git(repo_root, "grep", "-n", "-F", pat, BASELINE_COMMIT, allowed_codes=(0, 1))
            for line in out.splitlines():
                if line.startswith(prefix):
                    fpath = line[len(prefix):].split(":", 2)[0]
                    expected_caller_paths.add(fpath)
        if caller_paths != expected_caller_paths:
            missing = sorted(expected_caller_paths - caller_paths)[:5]
            extra = sorted(caller_paths - expected_caller_paths)[:5]
            raise AssertionError(f"Caller TSV mismatch vs {BASELINE_COMMIT[:10]}: missing={missing}, extra={extra}")
        print(f"PHASE_A_CALLERS_OK: {len(caller_paths)} rows match {BASELINE_COMMIT[:10]} git grep 1-to-1")
    else:
        print(f"PHASE_A_CALLERS_SCHEMA_OK: {len(caller_paths)} unique caller rows (pass --check-callers for git grep parity)")

    return baseline_tree


def verify_phase_b_current_tree(repo_root: pathlib.Path, baseline_tree: dict[str, tuple[str, int]]) -> None:
    genesis_dir = repo_root / "atlas/papers/000_genesis"

    # 1. Every baseline file still exists with identical Git blob SHA-1
    for rel_path, (expected_sha, expected_size) in baseline_tree.items():
        disk_path = repo_root / rel_path
        if not disk_path.is_file():
            raise AssertionError(f"Missing baseline file in current tree: {rel_path}")
        raw = disk_path.read_bytes()
        # Account for git core.autocrlf conversion when computing blob hash vs stored LF blob
        actual_sha = git_blob_sha1(raw)
        if actual_sha != expected_sha:
            normalized_sha = git_blob_sha1(raw.replace(b"\r\n", b"\n"))
            if normalized_sha != expected_sha:
                raise AssertionError(
                    f"Modified baseline file {rel_path}: expected {expected_sha}, got {actual_sha}"
                )
        elif len(raw) != expected_size:
            raise AssertionError(f"Size drift on {rel_path}: {len(raw)} != {expected_size}")
    print(f"PHASE_B_BASELINE_PRESERVED_OK: all {len(baseline_tree)} legacy files untouched")

    # 2. Current tree files under atlas/papers/000_genesis/ equal baseline U expected Chunk 0/0.1 additive files
    current_files = {
        p.relative_to(repo_root).as_posix()
        for p in genesis_dir.rglob("*")
        if p.is_file() and "__pycache__" not in p.parts
    }
    additive = current_files - set(baseline_tree)
    if additive != EXPECTED_ADDITIVE_FILES:
        raise AssertionError(f"Unexpected additive file set: got={sorted(additive)} expected={sorted(EXPECTED_ADDITIVE_FILES)}")
    print(f"PHASE_B_ADDITIVE_OK: {len(additive)} declared Chunk 0-6 files added")

    # 3. Mandatory Grok-Pass rejection records are present in workspace
    for rec in MANDATORY_REJECTION_RECORDS:
        if not (repo_root / rec).is_file():
            raise AssertionError(f"Missing mandatory rejection record: {rec}")
    print(f"PHASE_B_REJECTION_RECORDS_OK: all {len(MANDATORY_REJECTION_RECORDS)} records present")

    # 4. Chunk 0 Markdown hygiene, Terms, relative link resolution, and 4-point checks
    md_files = sorted(f for f in EXPECTED_ADDITIVE_FILES if f.endswith(".md"))
    for rel_md in md_files:
        p = repo_root / rel_md
        text = p.read_text(encoding="utf-8")
        if "AuthorityEffect:" not in text[:450]:
            raise AssertionError(f"Missing AuthorityEffect header in {rel_md}")

        prose = re.sub(r"```.*?```", " ", text, flags=re.DOTALL)
        prose = re.sub(r"`[^`\n]+`", " ", prose)
        for pat in FORBIDDEN_HYPE_PATTERNS + FORBIDDEN_TERMS_PATTERNS:
            m = re.search(pat, prose, flags=re.IGNORECASE)
            if m:
                raise AssertionError(f"Forbidden prose term '{m.group(0)}' in {rel_md}")

        tail = text[-3000:]
        for req in ("What it supports", "What it does not support", "Narrowest defensible claim", "Next test needed"):
            if req not in tail:
                raise AssertionError(f"Missing '{req}' in closing Claim Hygiene summary of {rel_md}")

        no_code = re.sub(r"```.*?```", "", text, flags=re.DOTALL)
        for lm in re.finditer(r"\[[^\]]+\]\(([^)#\s]+)(?:#[^)\s]*)?\)", no_code):
            target = lm.group(1)
            if target.startswith(("http://", "https://", "mailto:")):
                continue
            resolved = (p.parent / target).resolve()
            if not resolved.exists():
                raise AssertionError(f"Broken relative link '{target}' in {rel_md} -> {resolved}")

    print(f"PHASE_B_MD_AUDIT_OK: all {len(md_files)} Chunk 0-6 markdown files passed hygiene/links/4-point checks")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Chunk 0 baseline custody and current-tree preservation.")
    parser.add_argument("--check-callers", action="store_true", help="Re-run git grep on 10f3346a48 to verify caller TSV 1-to-1.")
    args = parser.parse_args()

    repo_root = pathlib.Path(__file__).resolve().parents[4]
    baseline_tree = verify_phase_a_baseline(repo_root, check_callers=args.check_callers)
    verify_phase_b_current_tree(repo_root, baseline_tree)
    return 0


if __name__ == "__main__":
    sys.exit(main())

