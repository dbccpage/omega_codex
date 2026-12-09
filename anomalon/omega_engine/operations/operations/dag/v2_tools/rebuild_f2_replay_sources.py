"""Prepare current F2 replay inputs from the preserved canonical source manifests."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import subprocess
from pathlib import Path

try:
    from anomalon.omega_engine.operations.operations.dag.v2_tools.repair_evidence_paths import current_path, relocation_paths
except ImportError:
    from repair_evidence_paths import current_path, relocation_paths

ROOT = Path(__file__).resolve().parents[6]
LEAN_MOVES = "dag/derivations/lean_receipt_relocations.json"
# Each family advances when its own inputs change. Keep the preceding edition for provenance.
SOURCE_EDITIONS = {
    "f2_fundamental_calculus": (22, 20),
    "f2_dyadic_schedules": (22, 20),
    "f2_score_bounds": (22, 21),
}
SUPPORT = "code/rust/checks/checks_g09/tests/support/current_custody.rs"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve(path: str, moves: dict[str, str]) -> str:
    candidate = current_path(path, moves)
    if not (ROOT / candidate).is_file() and path.startswith("code/rust/checks/"):
        alias = path.replace("code/rust/checks/", "code/rust/src/checks/", 1)
        candidate = current_path(alias, moves)
    candidate = candidate.replace("atlas/archive/040_lggr/", "atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/", 1)
    candidate = candidate.replace("atlas/archive/005_local_green_global_red_lggr/", "atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/", 1)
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
    prior = f"dag/v2/receipts/f2_replay_sources/v{SOURCE_EDITIONS[family][1]}/{family}.json"
    basis = "The F2 suite binds the current Lean source registry, derivation layout and receipt resolver after the FM source transfers."
    if family == "f2_score_bounds":
        basis += " The score replay also binds the root Lake configuration for the shared math, archived recovery and MUB sources."
    return {
        **original,
        "inputs": sorted(inputs, key=lambda entry: entry["path"]),
        "current_replay_sources": {
            "baseline_revision": baseline,
            "canonical_manifest_path": canonical,
            "canonical_manifest_sha256": sha256(ROOT / canonical),
            "basis": basis,
            "execution_status": "Execution is recorded separately by the gated Rust replay receipt",
            "parallel_math_edition": {
                "revision": "2a21af10aa10c8e7bb68300fa1820e046a291d4c",
                "source_manifest_path": f"dag/v2/receipts/f2_replay_sources/v7/{family}.json",
                "execution_receipt_path": (
                    "dag/derivations/integration/verification/evidence/gated_execution_receipts/"
                    f"current/v11/test_{family}.json"
                ),
            },
            "previous_manifest_path": prior,
            "previous_manifest_sha256": sha256(ROOT / prior),
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    current = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip()
    for family, (edition, _) in SOURCE_EDITIONS.items():
        relative = f"dag/v2/receipts/f2_replay_sources/v{edition}/{family}.json"
        path = ROOT / relative
        existing = path.read_bytes() if path.is_file() else None
        previous = json.loads(existing) if existing is not None else None
        baseline = previous["current_replay_sources"]["baseline_revision"] if previous else current
        manifest = build(family, baseline)
        encoded = (json.dumps(manifest, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
        if existing is not None:
            if existing != encoded:
                raise ValueError(f"Replay inputs differ from {relative}; select a new source edition")
        else:
            if args.check or subprocess.run(
                ["git", "-C", str(ROOT), "cat-file", "-e", f"HEAD:{relative}"], stderr=subprocess.DEVNULL,
            ).returncode == 0:
                raise ValueError(f"Missing replay manifest: {relative}")
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as output:
                output.write(encoded)
        print(f"{family}: {len(manifest['inputs'])} current input files")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
