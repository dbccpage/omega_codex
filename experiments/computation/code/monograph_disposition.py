"""File register for the one live computation monograph.

One row per tracked file under ``experiments/computation`` and ``experiments/z_jhc``.
The z_jhc bytes live at ``experiments/computation/intake/z_jhc``.
``experiments/z_jhc/README.md`` points there.
``DUPLICATE`` is allowed only with byte-identity evidence or a supersession record.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
REGISTER = "experiments/computation/monograph_disposition.jsonl"
SUPPORT_MAP = "experiments/computation/monograph_support.jsonl"
SUPPORT_CODE = "experiments/computation/code/monograph_support.py"
LIVE = "experiments/computation/paper.md"
HISTORICAL = (
    "experiments/computation/from_u0_to_computation/paper.md",
    "experiments/computation/witnessed_difference_erasure/paper.md",
)
INTAKE = "experiments/computation/intake/z_jhc/"
POINTER = "experiments/z_jhc/README.md"
CHAPTER_SOURCE = {
    "experiments/computation/COMPUTATION_REVIEW.md",
    "experiments/computation/from_u0_to_computation/sources/u0_to_a_bit.md",
    "experiments/computation/from_u0_to_computation/sources/what_is_a_classical_computation.md",
    "experiments/computation/from_u0_to_computation/sources/what_is_classical_computation.md",
    INTAKE + "fugu.md",
    INTAKE + "pfp_classical_computation/what_is_computation.md",
    INTAKE + "witnessed_internal_transition.md",
}
WORDING_PRESSURE = {
    INTAKE + "chatgpt_vs_jeremy_what_is_a_computation.md",
    INTAKE + "classical_computation_definitions.md",
    INTAKE + "deepseek.md",
    INTAKE + "gemini_carbon_high.md",
}
EXTERNAL_NOTES = {
    "experiments/computation/from_u0_to_computation/sources/p_vs_np_and_eth_from_genesis.md",
    "experiments/computation/p_vs_np_and_eth_from_genesis.md",
    "experiments/computation/sources/google_cogentic_release.json",
}
AXIOM_AUDITS = {
    "experiments/computation/from_u0_to_computation/evidence/lean_axiom_audit.json",
    "experiments/computation/witnessed_difference_erasure/evidence/lean_axiom_audit.json",
    INTAKE + "pfp_classical_computation/evidence/lean_axiom_audit.json",
}
CLASSES = {
    "LIVE_MANUSCRIPT",
    "HISTORICAL_MANUSCRIPT",
    "CHAPTER_SOURCE",
    "CHECK",
    "FROZEN_EVIDENCE",
    "EXTERNAL_COMPARISON",
    "WORDING_PRESSURE",
    "DUPLICATE",
    "OUT_OF_TREE_RADAR",
}
SLICE_PATHS = (
    REGISTER,
    "experiments/computation/code/monograph_disposition.py",
    "experiments/computation/code/tests/test_monograph_disposition.py",
    SUPPORT_MAP,
    SUPPORT_CODE,
    "experiments/computation/code/tests/test_monograph_support.py",
)


def row(path: str, kind: str, needs_review: bool, reason: str) -> dict:
    return {
        "path": path,
        "class": kind,
        "needs_review": needs_review,
        "reason": reason,
        "duplicate_evidence": None,
    }


def classify(path: str) -> dict:
    name = path.rsplit("/", 1)[-1]
    if path == LIVE:
        return row(path, "LIVE_MANUSCRIPT", False, "root live manuscript")
    if path in HISTORICAL:
        return row(path, "HISTORICAL_MANUSCRIPT", False, "companion manuscript kept for evidence bindings")
    if path in WORDING_PRESSURE:
        return row(path, "WORDING_PRESSURE", False, "model or textbook wording, not an authority")
    if path in CHAPTER_SOURCE:
        return row(path, "CHAPTER_SOURCE", False, "named source for a later chapter, authority none")
    if path in AXIOM_AUDITS or name == "lean_axiom_audit.json":
        return row(path, "CHECK", False, "axiom audit for one Lean package")
    if name.endswith(".lean") or name.endswith(".rs"):
        return row(path, "CHECK", False, "Lean or Rust witness source")
    if _witness_python(path):
        return row(path, "CHECK", False, "finite-witness Python check")
    if path.startswith("experiments/computation/sources/google_cogentic/") or path.startswith(
        "experiments/computation/sources/google_integer_factorization/"
    ):
        return row(path, "EXTERNAL_COMPARISON", False, "external paper kept as a comparison")
    if path in EXTERNAL_NOTES:
        return row(path, "EXTERNAL_COMPARISON", False, "ETH or release note kept as a comparison")
    if path == POINTER:
        return row(path, "FROZEN_EVIDENCE", False, "pointer to the intake tree")
    if path == REGISTER:
        return row(path, "FROZEN_EVIDENCE", False, "this file register")
    if path == SUPPORT_MAP:
        return row(path, "FROZEN_EVIDENCE", False, "claim-level support seed, not the whole book")
    if path == SUPPORT_CODE:
        return row(path, "CHECK", False, "support-map checker for the vision-ledger seed")
    if path.startswith("experiments/computation/dag/"):
        return row(path, "FROZEN_EVIDENCE", False, "computation graph card or receipt")
    if path in {
        "experiments/computation/source_inventory.jsonl",
        "experiments/computation/comp_merge.jsonl",
    }:
        return row(path, "FROZEN_EVIDENCE", False, "frozen inventory")
    if path.startswith(INTAKE + "_encyclopedia_intake/"):
        return row(path, "FROZEN_EVIDENCE", False, "encyclopedia intake")
    if name.endswith(".yaml"):
        return row(path, "FROZEN_EVIDENCE", False, "PFP packet yaml")
    if "/evidence/" in path:
        return row(path, "FROZEN_EVIDENCE", False, "evidence receipt")
    if path.startswith("experiments/computation/sources/snapshot_recovery/"):
        return row(path, "FROZEN_EVIDENCE", False, "snapshot copy with its own bytes")
    return row(path, "FROZEN_EVIDENCE", True, "not named by the slice-1 rules")


def _witness_python(path: str) -> bool:
    name = path.rsplit("/", 1)[-1]
    if not name.endswith(".py") or name == "__init__.py":
        return False
    if name.startswith(("test_", "check_")) or name.endswith("_check.py"):
        return True
    if any(token in name for token in ("replay", "census", "verifier")):
        return True
    if "/code/claims/" in path or "/code/support/" in path:
        return True
    return "/e2e_reframing_suite/" in path


def git_ls_files(repo: Path = REPO) -> list[str]:
    out = subprocess.check_output(
        ["git", "ls-files", "experiments/computation", "experiments/z_jhc"],
        cwd=repo,
        text=True,
    )
    return [line for line in out.splitlines() if line]


def write_paths(repo: Path = REPO) -> list[str]:
    paths = set(git_ls_files(repo))
    for extra in SLICE_PATHS:
        if extra == REGISTER or (repo / extra).is_file():
            paths.add(extra)
    return sorted(paths)


def load_register(repo: Path = REPO) -> list[dict]:
    text = (repo / REGISTER).read_text(encoding="utf-8")
    return [json.loads(line) for line in text.splitlines() if line.strip()]


def write_register(repo: Path = REPO) -> list[dict]:
    rows = [classify(path) for path in write_paths(repo)]
    payload = "".join(json.dumps(item, ensure_ascii=False, separators=(", ", ": ")) + "\n" for item in rows)
    (repo / REGISTER).write_text(payload, encoding="utf-8", newline="\n")
    return rows


def _hex64(value: object) -> bool:
    return isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def _digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def duplicate_evidence_ok(item: dict, root: Path | None) -> bool:
    evidence = item.get("duplicate_evidence")
    if not isinstance(evidence, dict):
        return False
    kind = evidence.get("kind")
    path = item.get("path")
    if kind == "byte_identity":
        canonical = evidence.get("canonical_path")
        digest = evidence.get("sha256")
        if not isinstance(canonical, str) or not canonical or canonical == path or not _hex64(digest):
            return False
        if root is None:
            return True
        left = root / path
        right = root / canonical
        if not left.is_file() or not right.is_file():
            return False
        return _digest(left) == digest and _digest(right) == digest
    if kind == "supersession":
        surviving = evidence.get("surviving_path")
        replaced = evidence.get("replaced_sha256")
        if not isinstance(surviving, str) or not surviving or surviving == path or not _hex64(replaced):
            return False
        if root is not None and not (root / surviving).is_file():
            return False
        return True
    return False


def check_rows(rows: list[dict], tracked: list[str], root: Path | None = None) -> list[str]:
    errors: list[str] = []
    paths = [item.get("path") for item in rows]
    if any(not isinstance(path, str) or not path for path in paths):
        errors.append("a row is missing a path")
    if len(paths) != len(set(paths)):
        errors.append("a path has more than one row")
    if set(paths) != set(tracked):
        missing = sorted(set(tracked) - set(paths))
        extra = sorted(set(paths) - set(tracked))
        errors.append(f"row count {len(rows)} does not match git ls-files {len(tracked)}")
        if missing:
            errors.append(f"missing from register: {missing[0]}")
        if extra:
            errors.append(f"not tracked: {extra[0]}")
    papers = sorted(path for path in tracked if path.rsplit("/", 1)[-1] == "paper.md")
    expected = sorted((LIVE, *HISTORICAL))
    if papers != expected:
        errors.append("paper.md set is not the live manuscript plus the two historical companions")
    by_path = {item.get("path"): item for item in rows}
    live = by_path.get(LIVE)
    if live is None or live.get("class") != "LIVE_MANUSCRIPT":
        errors.append("missing live manuscript")
    for path in HISTORICAL:
        item = by_path.get(path)
        if item is None or item.get("class") != "HISTORICAL_MANUSCRIPT":
            errors.append(f"missing historical manuscript {path}")
    live_count = sum(1 for item in rows if item.get("class") == "LIVE_MANUSCRIPT")
    if live_count != 1:
        errors.append(f"live manuscript count {live_count}")
    for item in rows:
        if item.get("class") not in CLASSES:
            errors.append(f"unknown class for {item.get('path')}")
        if not isinstance(item.get("needs_review"), bool):
            errors.append(f"needs_review is not a boolean for {item.get('path')}")
        reason = item.get("reason")
        if not isinstance(reason, str) or not reason.strip():
            errors.append(f"empty reason for {item.get('path')}")
        if item.get("class") == "DUPLICATE":
            if not duplicate_evidence_ok(item, root):
                errors.append(f"DUPLICATE without evidence for {item.get('path')}")
        elif item.get("duplicate_evidence") is not None:
            errors.append(f"duplicate evidence on a non-duplicate {item.get('path')}")
    return errors


def main(argv: list[str]) -> int:
    command = argv[1] if len(argv) > 1 else "check"
    if command == "write":
        rows = write_register()
        print(f"wrote {len(rows)} rows to {REGISTER}")
        return 0
    if command != "check":
        print("use write or check", file=sys.stderr)
        return 2
    rows = load_register()
    errors = check_rows(rows, git_ls_files(), REPO)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"checked {len(rows)} rows")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
