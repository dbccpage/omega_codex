"""Join all compiled matrix ranges and export the physical exclusion over both charts.

The directory is the --emit destination of verify_matrix_cells.py. All eight
half-open ranges must be complete. Inputs, generated sources, and compiled
modules must correspond to their receipts before any assembly starts.
"""

import argparse
import json
from pathlib import Path

from verify_matrix_cells import (
    ARCS, COUNTS, PACKAGE, SIZE, axiom_guard, dependency_key, digest, evidence_file, inputs_digest,
    joined, label, run_lean, source_text,
)
from witness_shards import read_manifest


def partition(items, counts=COUNTS):
    groups = [[] for _ in counts]
    for receipt, info in items:
        arc, first, stop = (info[k] for k in ("arc", "first", "stop"))
        if (any(type(k) is not int for k in (arc, first, stop)) or not 0 <= arc < len(counts)
                or not 0 <= first < stop <= counts[arc] or first // SIZE != (stop - 1) // SIZE):
            raise ValueError(f"invalid addressed range in {receipt}")
        if receipt.name != f"{label(arc, first, stop)}.receipt.json":
            raise ValueError(f"receipt name differs from its interval: {receipt}")
        groups[arc].append((first, stop, receipt, info))
    for arc, ranges in enumerate(groups):
        offset = 0
        ranges.sort(key=lambda r: (r[0], r[1]))
        for first, stop, _, _ in ranges:
            if first != offset:
                raise ValueError(f"gap or overlap at arc {arc}, index {offset}, next starts at {first}")
            offset = stop
        if offset != counts[arc]:
            raise ValueError(f"missing interval in arc {arc} starting at index {offset}")
    return groups


def receipts(directory):
    return [(p, json.loads(p.read_bytes())) for p in (directory / "WaveAMatrixReceipts").glob("*.receipt.json")]


def validate_inputs(groups, trusted_shards):
    fingerprints = {}
    for arc, ranges in enumerate(groups):
        for first, stop, receipt, info in ranges:
            source = receipt.with_name(f"{label(arc, first, stop)}.lean")
            obj = source.with_suffix(".olean")
            source_only = info["source_only"]
            if type(source_only) is not bool:
                raise ValueError(f"invalid replay mode in {receipt}")
            expected = source_text(arc, first, stop, source_only)
            key = dependency_key(arc, first, stop, source_only)
            if key not in fingerprints:
                fingerprints[key] = inputs_digest(arc, first, stop, source_only)
            inputs = fingerprints[key]
            if (info["inputs_sha256"] != inputs or not source.is_file() or not obj.is_file()
                    or source.read_text() != expected or digest(source) != info["source_sha256"]
                    or digest(obj) != info["olean_sha256"]):
                raise ValueError(f"missing, stale, or altered compiled receipt: {receipt}")
            sha = digest(evidence_file(arc, first))
            if sha != info["shard_sha256"] or sha != trusted_shards[arc, first//SIZE*SIZE]:
                raise ValueError(f"matrix input differs from receipt or manifest: {receipt}")


def validate(directory):
    groups = partition(receipts(directory))
    manifest = read_manifest(PACKAGE / "certs/matrix_evidence")
    validate_inputs(groups, {(r["arc"], r["first"]): r["sha256"] for r in manifest["shards"]})
    return groups


def arc_module(arc, ranges, stop=None):
    stop = COUNTS[arc] if stop is None else stop
    names = [label(arc, first, stop) for first, stop, _, _ in ranges]
    imports = "\n".join(f"import WaveAMatrixReceipts.{name}" for name in names)
    proofs = [f"MUBFullBridge.MatrixEvidence.{name}.checked" for name in names]
    return f"""import MUBFullBridge.MatrixEvidenceRanges
import MUBFullBridge.CompactCoverData
{imports}
namespace MUBFullBridge.MatrixEvidence.Arc{arc}Complete
open CompactCover
theorem checked : RangeChecked {ARCS[arc]}.rows {arc} 0 {stop} :=
  {joined(proofs)}
{axiom_guard("checked")}
end MUBFullBridge.MatrixEvidence.Arc{arc}Complete
"""


def final_module():
    imports = "\n".join(f"import WaveAMatrixReceipts.Arc{a}Complete" for a in range(len(ARCS)))
    proofs = " ".join(f"MatrixEvidence.Arc{a}Complete.checked" for a in range(len(ARCS)))
    return f"""import MUBFullBridge.PhysicalCircleCover
{imports}
namespace MUBFullBridge.MatrixCorpus
open QuaternionicBridge CompactCover MatrixEvidence MidpointBraRounding SingleRoundWitness
theorem checked : PhysicalCellExclusion.EveryPhysicalCell :=
  PhysicalCellExclusion.everyPhysicalCell_of_ranges {proofs}
theorem unit_phase_exclusion
    (l : Fin 2) (negative : Bool) (u : ℂ) (hu : ‖u‖ = 1)
    (v : RayVector) (hv : Normalized v)
    (ho : ∀ m, innerH (equalSignRay (decide (l.val = 1)) negative m u) v = 0) :
    ¬ ∀ j, Unbiased (physicalMeasurement j) v :=
  PhysicalCellExclusion.unit_phase_exclusion checked l negative u hu v hv ho
{axiom_guard("checked")}
{axiom_guard("unit_phase_exclusion")}
end MUBFullBridge.MatrixCorpus
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    groups = validate(args.directory)
    for arc, ranges in enumerate(groups):
        run_lean(args.directory, f"Arc{arc}Complete", arc_module(arc, ranges))
    output = run_lean(args.directory, "Complete", final_module())
    print(f"Kernel-joined all {sum(COUNTS):,} indexed cells in {output}.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError) as error:
        raise SystemExit(str(error))
