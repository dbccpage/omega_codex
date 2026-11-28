"""Check the local inverse maps, phase counts, cubic differences and modular face fixture."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from check_lean_package import ROOT, require
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest
from guide_routes import read_guide

KEY = "phase_count"
NOTE = "derivations/phase_count.md"
RECORD = "derivations/phase_count.json"
LEAN = "code/PhaseCount.lean"
RUST = "code/phase_count.rs"
MODULES = (
    "WitnessedDifference.AdditiveTensorCompletion", "WitnessedDifference.DaggerObserverPairing",
    "WitnessedDifference.FiniteHermitianization", "Computation.SignedSumCount", "Computation.PeelOneForm",
    "Computation.PhiOneDichotomyFixtures",
)
CARDS = {"SignedSumCount": "DER-193", "PeelOneForm": "DER-11000", "PhiOneDichotomyFixtures": "DER-12910"}
ROUTES = {"CMP-013": ("SignedSumCount", "PhiOneDichotomyFixtures"),
          "CMP-015": ("PhiOneDichotomyFixtures",), "CMP-016": ("SignedSumCount",),
          "CMP-018": tuple(CARDS), "CMP-022": ("SignedSumCount", "PeelOneForm"), "CMP-023": ("SignedSumCount",)}
THEOREMS = ["extend_read", "read_extend", "fold_complement", "toggle_value", "weighted_toggle",
            "same_squared_row", "zero_row", "probe_counts", "probe_model_count", "two_bit_counts",
            "raw_formula_gap", "parsimony_gap_shift", "domain_factor", "cubic_whole_rows",
            "cubic_polynomials", "delta_linear_shift", "delta_constant_shift", "third_linear_shift", "cubic_third",
            "third_does_not_determine_count", "cubic_report_counts", "complement_report",
            "cubic_count_attainment", "cubic_count_radius_lower", "every_face_deletion"]
TESTS = ["all_three_bit_tables_with_the_cubic_report_have_sharp_count_radius_three",
         "cnf_rows_and_input_zeros_round_trip_with_empty_and_repeated_terms",
         "equal_cubic_differences_allow_distinct_zero_counts",
         "five_modular_faces_have_three_extensions_after_each_deletion",
         "phase_flip_preserves_every_squared_output_but_the_probe_reads_zeros",
         "unique_auxiliary_bits_preserve_count_and_dilute_a_uniform_probe"]


def source_path(module):
    return "lean4/" + module.replace(".", "/") + ".lean"


def source_bytes(graph, path):
    return subprocess.check_output(["git", "-C", graph["source_root"], "show", graph["guide"]["repository_revision"]+":"+path])


def imports(raw):
    return re.findall(r"^import ([\w.]+)\s*$", raw.decode("utf8"), re.M)


SAT_NOTE = "derivations/counted_k_sat.md"
SAT_PREFIX = "experiments/anthropic_math_ideas/eth/proof/consequences/"
SAT_AREAS = ("CountKSat/", "ThmCount/")


def counted_k_sat_inputs(root, graph, rows):
    release = json.loads((root/graph["external_complexity_evidence"]).read_bytes())
    revision = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
    require(release["revision"] == revision and graph["counted_k_sat"] == SAT_NOTE, SAT_NOTE)
    ledger = (root/release["imports"]).read_bytes()
    require(digest(ledger) == release["imports_sha256"], release["imports"])
    imports_by_id = {entry["source_id"]: entry for entry in map(json.loads, ledger.splitlines())}
    reviewed = {}
    for row in rows:
        path = row["path"]
        if not path.startswith(tuple(SAT_PREFIX + area for area in SAT_AREAS)) or not path.endswith(".lean"):
            continue
        raw = Path(row["location"]).read_bytes()
        snap = row["git_snapshot"]
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        entry = imports_by_id[row["id"]]
        require(snap["revision"] == revision and snap["blob"] == blob and digest(raw) == row["sha256"]
                and snap["path"] == path.removeprefix("experiments/anthropic_math_ideas/")
                and entry["package"] == "eth" and entry["module"] == path[len(SAT_PREFIX):-5].replace("/", ".")
                and row["review_status"] == "reviewed_in_full" and row["authority_effect"] == "None"
                and row["reviewed_ranges"] == [[1, row["line_count"]]] and SAT_NOTE in row["review_notes"], path)
        reviewed[row["id"]] = {"path": snap["path"], "blob": blob, "sha256": row["sha256"],
                               "imports": entry["imports"], "implicit_init": entry["implicit_init"]}
    require(len(reviewed) == 17, SAT_NOTE)
    expected_nodes = {"CMP-013", "CMP-018", "CMP-029"}
    actual_nodes = {n["id"] for n in graph["nodes"] if "counted_k_sat" in n.get("supplemental_evidence", {})}
    require(actual_nodes == expected_nodes, SAT_NOTE)
    for n in graph["nodes"]:
        if n["id"] in expected_nodes:
            route = n["supplemental_evidence"]["counted_k_sat"]
            require(route["source_refs"] == sorted(reviewed) and set(reviewed) <= set(n["source_refs"])
                    and SAT_NOTE in n["review_notes"] and route["review_note"] == SAT_NOTE
                    and route["receipt"] == RECORD and route["authority_effect"] == "None", n["id"])
    return {"revision": revision, "credit": release["credit"], "reviewed_sources": reviewed}


def inputs(root, graph, rows):
    by_path = {r["path"]: r for r in rows}
    paper_path = "atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md"
    paper = by_path[paper_path]
    paper_bytes = (root.parents[1]/paper_path).read_bytes()
    require(digest(paper_bytes) == paper["sha256"] and paper["authority_effect"] == "None"
            and paper["review_status"] == "reviewed_in_full", paper_path)
    paper_source = {"id": paper["id"], "path": paper_path, "sha256": paper["sha256"],
                    "credit": "Jeremy H. Carroll, Projection Obstruction for Factorized States, v6.9.26, CC BY 4.0",
                    "sections": ["7.5, Theorem 7.5", "7.6, Theorem 7.8", "7.8, Corollary 7.11"]}
    guide = read_guide(graph, rows)
    guide_nodes = {n["id"]: n for n in guide["nodes"]}
    bound = {}
    for module in MODULES:
        path = source_path(module)
        data = source_bytes(graph, path)
        deps = imports(data)
        require(set(deps) <= bound.keys(), "missing or late dependency in " + module)
        item = {"path": path, "sha256": digest(data), "explicit_imports": deps, "implicit_init": True}
        if path in by_path:
            r = by_path[path]
            require(r["sha256"] == item["sha256"] == digest(Path(r["location"]).read_bytes())
                    and r["review_status"] == "reviewed_in_full" and r["reviewed_ranges"] == [[1, r["line_count"]]]
                    and NOTE in r["review_notes"] and r["authority_effect"] == "None", path)
            card = CARDS[module.rsplit(".", 1)[1]]
            require(guide_nodes[card]["artifacts"]["lean_file"] == path, card)
            item.update(source_id=r["id"], primary_card=card)
        bound[module] = item
    require(set(imports((root/LEAN).read_bytes())) == {"Computation."+n for n in CARDS}, LEAN)
    nodes = {n["id"]: n for n in graph["nodes"]}
    require(graph[KEY] == RECORD and {k for k, n in nodes.items() if KEY in n.get("supplemental_evidence", {})}
            == set(ROUTES), KEY)
    for k, modules in ROUTES.items():
        n = nodes[k]
        route = n["supplemental_evidence"][KEY]
        ids = [bound["Computation."+name]["source_id"] for name in modules]
        require(route["source_refs"] == ids and set(ids) <= set(n["source_refs"]) and NOTE in n["review_notes"]
                and route["review_note"] == NOTE and route["receipt"] == RECORD and route["authority_effect"] == "None", k)
    rust = guide_nodes["DER-12910"]["artifacts"]["rust_modules"] + [
        "code/rust/src/checks/checks_g07/tests/test_black_holes_and_phi1_m8_m9.rs"]
    local = [NOTE, SAT_NOTE, LEAN, RUST, "code/check_phase_count.py", "code/guide_routes.py",
             "code/check_round_prediction.py", "code/check_stack_projection.py", "code/check_lean_package.py",
             "code/external_imports.py", "code/restore_snapshot.py"]
    return {"revision": graph["guide"]["repository_revision"], "guide_sha256": graph["guide"]["sha256"],
            "projection_paper": paper_source,
            "counted_k_sat": counted_k_sat_inputs(root, graph, rows), "modules": bound, "historical_rust_sources_inspected": {p: digest(source_bytes(graph, p)) for p in rust},
            "local_sha256": {p: digest((root/p).read_bytes()) for p in local}}


def replay(root, graph):
    host = root.parents[1]
    require((host/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "Lean toolchain")
    with tempfile.TemporaryDirectory() as tmp:
        cache = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in MODULES:
            path = source_path(module)
            dst = cache/path.removeprefix("lean4/")
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(source_bytes(graph, path))
            subprocess.run(["lean", "--root", tmp, "-o", str(dst.with_suffix(".olean")), str(dst)],
                           env=env, cwd=host, check=True)
        axioms = declarations(root, LEAN, THEOREMS, "PhaseCount", cache)
    rust_controls(RUST, TESTS)
    return {"axioms_by_declaration": axioms, "rust_tests": TESTS,
            "lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()}


def validate(root, graph, rows, receipt=None):
    if receipt is None:
        receipt = json.loads((root/RECORD).read_bytes())
    require(receipt["authority_effect"] == "None" and receipt["inputs"] == inputs(root, graph, rows), RECORD)
    run = receipt["local_replay"]
    require(set(run["axioms_by_declaration"]) == {"ComputationReview.PhaseCount."+n for n in THEOREMS}
            and all(set(a) <= {"propext", "Quot.sound", "Classical.choice"} for a in run["axioms_by_declaration"].values())
            and "4.33.0" in run["lean_version"] and run["rust_tests"] == TESTS, RECORD)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    rows = list(map(json.loads, (ROOT/graph["source_inventory"]).read_bytes().splitlines()))
    receipt = {"authority_effect": "None", "inputs": inputs(ROOT, graph, rows), "local_replay": replay(ROOT, graph)}
    validate(ROOT, graph, rows, receipt)
    if args.record:
        (ROOT/RECORD).write_text(json.dumps(receipt, ensure_ascii=False, indent=2)+"\n", encoding="utf8", newline="\n")
    else:
        require(receipt == json.loads((ROOT/RECORD).read_bytes()), RECORD)
    print(f"{len(THEOREMS)} local Lean declarations and {len(TESTS)} Rust controls passed.")


if __name__ == "__main__":
    main()
