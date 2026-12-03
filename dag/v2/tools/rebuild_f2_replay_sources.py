"""Prepare current F2 replay inputs from the preserved canonical source manifests."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import subprocess
from pathlib import Path

from dag.v2.tools.repair_evidence_paths import current_path, relocation_paths

ROOT = Path(__file__).resolve().parents[3]
LEAN_MOVES = "dag/derivations/lean_receipt_relocations.json"
FAMILIES = ("f2_fundamental_calculus", "f2_dyadic_schedules", "f2_score_bounds")
SUPPORT = "code/rust/checks/checks_g09/tests/support/current_custody.rs"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve(path: str, moves: dict[str, str]) -> str:
    candidate = current_path(path, moves)
    if not (ROOT / candidate).is_file() and path.startswith("code/rust/checks/"):
        alias = path.replace("code/rust/checks/", "code/rust/src/checks/", 1)
        candidate = current_path(alias, moves)
    candidate = candidate.replace("atlas/archive/040_lggr/", "atlas/archive/100_lggr/", 1)
    if not (ROOT / candidate).is_file():
        with (ROOT / "dag/derivation_layout.tsv").open(encoding="utf-8", newline="") as stream:
            layout = {row["previous_path"]: row["current_path"] for row in csv.DictReader(stream, delimiter="\t")}
        candidate = layout.get(candidate, candidate)
    if not (ROOT / candidate).is_file():
        raise ValueError(f"Unresolved current input: {path} -> {candidate}")
    return candidate


def build(family: str, baseline: str) -> dict:
    canonical = f"dag/derivations/09_information/{family}/sources.json"
    original = json.loads((ROOT / canonical).read_text(encoding="utf-8"))
    moves = relocation_paths(ROOT)
    lean_moves = json.loads((ROOT / LEAN_MOVES).read_text(encoding="utf-8"))
    moves.update((old, new) for old, new in lean_moves.items() if old.endswith(".lean"))
    inputs = []
    for entry in original["inputs"]:
        mapped = resolve(entry["path"], moves)
        inputs.append({
            **entry,
            "path": mapped,
            "sha256": sha256(ROOT / mapped),
            "previous_path": entry["path"],
            "previous_sha256": entry["sha256"],
        })
    for extra in (SUPPORT, "dag/derivation_layout.tsv", "code/rust/math/directory_moves.tsv", LEAN_MOVES):
        inputs.append({"path": extra, "sha256": sha256(ROOT / extra)})
    names = [entry["path"] for entry in inputs]
    if len(names) != len(set(names)):
        raise ValueError(f"Duplicate replay inputs for {family}")
    prior = f"dag/v2/receipts/f2_replay_sources/v4/{family}.json"
    return {
        **original,
        "inputs": sorted(inputs, key=lambda entry: entry["path"]),
        "current_replay_sources": {
            "baseline_revision": baseline,
            "canonical_manifest_path": canonical,
            "canonical_manifest_sha256": sha256(ROOT / canonical),
            "basis": "The current suite, mutation helper and Rust and Lean path maps used for the FM math layout.",
            "execution_status": "Execution is recorded separately by the gated Rust replay receipt",
            "previous_manifest_path": prior,
            "previous_manifest_sha256": sha256(ROOT / prior),
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    out = ROOT / "dag/v2/receipts/f2_replay_sources/v5"
    out.mkdir(parents=True, exist_ok=True)
    current = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip()
    for family in FAMILIES:
        path = out / f"{family}.json"
        previous = json.loads(path.read_text(encoding="utf-8")) if path.exists() else None
        baseline = previous["current_replay_sources"]["baseline_revision"] if previous else current
        manifest = build(family, baseline)
        encoded = json.dumps(manifest, ensure_ascii=False, indent=2) + "\n"
        if args.check:
            if not path.is_file() or path.read_text(encoding="utf-8") != encoded:
                raise ValueError(f"Replay inputs differ: {path.relative_to(ROOT)}")
        else:
            path.write_text(encoded, encoding="utf-8", newline="\n")
        print(f"{family}: {len(manifest['inputs'])} current input files")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
