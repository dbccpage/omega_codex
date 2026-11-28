"""Pinned source and receipt helpers for stack projection."""
from custody import digest
from custody import require
from pathlib import Path
import json
import subprocess


RECORD = "derivations/stack_projection_evidence.json"


NOTE = "derivations/stack_projection.md"


LEAN = "code/StackProjection.lean"


RUST = "code/stack_projection.rs"


RING_LEAN = "code/IsingCycle.lean"


RING_RUST = "code/ising_cycle.rs"


MODULES = ["BinaryStackTape", "StackRoutines", "StackMachineSimulation"]


THEOREMS = ["same_prefix_iff_same_reports", "window_after_pops", "no_next_report",
            "one_fewer_bit_fails", "framed_pop", "guarded_copy"]


TESTS = ["both_guarded_copy_clauses_are_needed", "degree_three_conjugation_keeps_the_central_z",
         "reattaching_the_tail_preserves_a_pop", "sharp_prefix_for_every_small_positive_window"]


RING_THEOREMS = ["five_site_pairs", "five_site_stars", "four_site_boundary",
                 "pulse_preserves_every_pair", "pulse_reverses_central_star", "common_prediction_error"]


RING_TESTS = ["all_pair_marginals_and_stars_on_five_sites", "opposite_sites_of_a_square_keep_coherence",
              "pulse_changes_star_and_preserves_all_pairs"]


def source_evidence(graph, sources):
    rows = {s["path"]: s for s in sources}
    reviewed = {}
    for row in sources:
        anchor = row.get("stack_projection_review")
        if not anchor:
            continue
        raw = Path(row["location"]).read_bytes()
        require(digest(raw) == row["sha256"], row["path"])
        lines = raw.decode("utf-8-sig").splitlines()
        n = anchor["line"]
        require(1 <= n <= len(lines) and anchor["text"] in lines[n - 1], row["path"])
        require(any(a <= n <= b for a, b in row["reviewed_ranges"]) and NOTE in row["review_notes"], row["id"])
        reviewed[row["path"]] = {"id": row["id"], "sha256": row["sha256"], "line": n, "anchor": anchor["text"]}

    repo = Path(graph["source_root"])
    revision = graph["guide"]["repository_revision"]
    archived = {}
    for module in MODULES:
        key = f"lean4/Computation/{module}.lean"
        path = f"dag/derivations/08_spine/obligation_derivations/evidence/{module}.json"
        raw = subprocess.check_output(["git", "-C", str(repo), "show", f"{revision}:{path}"])
        report = json.loads(raw)
        require(report["source"] == key and report["verified"] is True
                and report["source_sha256"] == reviewed[key]["sha256"]
                and report["theorems_checked"] == len(report["dependencies"]), path)
        require(report["toolchain"] == "leanprover/lean4:v4.33.0", path)
        for imported, expected in report["import_closure"].items():
            row = rows[imported]
            require(expected == row["sha256"] == digest(Path(row["location"]).read_bytes()), imported)
        archived[module] = {"receipt": path, "sha256": digest(raw), "direct_imports": report["direct_imports"],
                            "source_sha256": report["source_sha256"], "toolchain": report["toolchain"],
                            "axioms_by_declaration": report["dependencies"], "import_closure": report["import_closure"]}
    return reviewed, archived
