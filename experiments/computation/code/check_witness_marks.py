"""Bind witnessed-difference readings and replay exact mark counts."""
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

from check_lean_package import ROOT, require
from check_phase_count import imports, source_bytes, source_path
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest
from guide_routes import read_guide

KEY = "witness_marks"
NOTE = "derivations/witness_marks.md"
RECORD = "derivations/witness_marks.json"
LEAN = "code/WitnessMarks.lean"
RUST = "code/witness_marks.rs"
MODULES = (
    "WitnessedDifference.SignedGraphBalance", "Computation.TagColouring",
    "Computation.LocalTableau", "Computation.SATGraphGadgets", "Computation.WitnessedDifferenceErasure",
)
CARDS = {"WitnessedDifferenceErasure": "DER-44977", "DifferencePatchAlgebra": "DER-44978",
         "WitnessedOccurrenceCost": "DER-44985", "LinearMachineCompiler": "DER-44986"}
EXTERNAL = "experiments/anthropic_math_ideas/eth/proof/"
SUBDIRS = {"consequences/CountKSatRate": 10, "variables/CountedInstance": 2, "variables/SparsifyThenCount": 9}
ROUTES = {
    "CMP-004": "BC", "CMP-005": "AD", "CMP-006": "B", "CMP-009": "ABC",
    "CMP-013": "CDE", "CMP-014": "C", "CMP-015": "AC", "CMP-016": "ABD",
    "CMP-017": "C", "CMP-018": "ABDE", "CMP-029": "E",
}
SERIES = {"A": "WitnessedDifferenceErasure", "B": "DifferencePatchAlgebra", "C": "WitnessedOccurrenceCost", "D": "LinearMachineCompiler"}
THEOREMS = (
    "words_count", "markedBit_spec", "compatible_spec", "marked_count_cons", "marked_fiber", "marked_positive",
    "flip_markedBit", "flip_marked_count", "cube_sum_flip", "boundary_count_flip", "punctured_fano_weights",
    "repeated_same_ports", "compiled_weights_spec", "repeated_gadget_truth", "repeated_gadget_counts", "fits_compatible",
    "fits_transfer", "union_iff", "distinct_strings_at_pole", "repeated_literal_flags",
)
AXIOM_FREE = {"flip_markedBit", "cube_sum_flip", "repeated_literal_flags"}
PROPEXT_ONLY = {"markedBit_spec", "punctured_fano_weights", "repeated_gadget_counts", "fits_compatible"}
TESTS = ["all_pairs_of_ordered_three_port_reports",
         "deduplicating_side_units_preserves_every_assignment_on_the_declared_domain",
         "repeated_row_keeps_readouts_and_multiplies_histories",
         "repeating_negation_gadgets_changes_mark_counts_per_pole", "six_lines_have_nonuniform_mark_multiplicity",
         "two_distinct_flag_assignments_for_one_repeated_positive_literal"]


def reading(row):
    raw = Path(row["location"]).read_bytes()
    require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1, row["line_count"]]]
            and digest(raw) == row["sha256"] and len(raw.decode("utf-8-sig").splitlines()) == row["line_count"]
            and NOTE in row["review_notes"] and row["witness_mark_review"] and row["authority_effect"] == "None",
            row["path"])
    return raw, {"id": row["id"], "sha256": row["sha256"], "lines": [1, row["line_count"]],
                 "reading": row["witness_mark_review"]}


def inputs(root, graph, sources):
    rows = {s["path"]: s for s in sources}
    guide = {n["id"]: n for n in read_guide(graph, sources)["nodes"]}
    groups = {}
    audited = {}
    for key, name in SERIES.items():
        path = source_path("Computation." + name)
        row = rows[path]
        raw, binding = reading(row)
        groups[key] = {row["id"]}
        card = CARDS[name]
        artifacts = guide[card]["artifacts"]
        require(artifacts["lean_file"] == path and raw == source_bytes(graph, path), card)
        archive = source_bytes(graph, artifacts["receipt_json"])
        checked = json.loads(archive)
        require(checked["verified"] is True and checked["source"] == path
                and checked["source_sha256"] == row["sha256"], card)
        audited[path] = dict(binding, card=card, imports=imports(raw), implicit_init=True,
                             archived_receipt=artifacts["receipt_json"], receipt_sha256=digest(archive),
                             archived_dependencies=checked["dependencies"])

    release = json.loads((root/graph["external_complexity_evidence"]).read_bytes())
    require(release["revision"] == "11b6c7e3c927df2658f513b6b68ea7f8929c62c5", "external revision")
    ledger = (root/release["imports"]).read_bytes()
    require(digest(ledger) == release["imports_sha256"], "external imports")
    by_id = {e["source_id"]: e for e in map(json.loads, ledger.splitlines())}
    external = {}
    groups["E"] = set()
    for subdir, size in SUBDIRS.items():
        paths = [p for p in rows if p.startswith(EXTERNAL + subdir + "/") and p.endswith(".lean")]
        require(len(paths) == size, subdir)
        for path in paths:
            row = rows[path]
            raw, binding = reading(row)
            snap = row["git_snapshot"]
            oid = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + bytes([0]) + raw).hexdigest()
            entry = by_id[row["id"]]
            require(snap["revision"] == release["revision"] and snap["blob"] == oid
                    and snap["path"] == path.removeprefix("experiments/anthropic_math_ideas/")
                    and entry["package"] == "eth" and entry["module"] == path[len(EXTERNAL):].split("/", 1)[1][:-5].replace("/", "."), path)
            external[path] = dict(binding, upstream_path=snap["path"], git_blob=oid,
                                  imports=entry["imports"], implicit_init=entry["implicit_init"])
            groups["E"].add(row["id"])

    require(set(audited) | set(external) == {p for p, r in rows.items() if NOTE in r["review_notes"]}, NOTE)
    routes = {}
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get(KEY)
        if route is None:
            continue
        key = node["id"]
        refs = sorted(set().union(*(groups[group] for group in ROUTES[key])))
        require(route["source_refs"] == refs and set(refs) <= set(node["source_refs"])
                and route["receipt"] == RECORD and route["review_note"] == NOTE and NOTE in node["review_notes"]
                and route["authority_effect"] == "None", key)
        routes[key] = route
    require(set(routes) == set(ROUTES) and graph[KEY] == RECORD, KEY)
    native_imports = {}
    for module in MODULES:
        raw = source_bytes(graph, source_path(module))
        deps = imports(raw)
        require(set(deps) <= native_imports.keys(), "missing import for " + module)
        native_imports[module] = {"sha256": digest(raw), "imports": deps, "implicit_init": True}
    require(imports((root/LEAN).read_bytes()) == [MODULES[-1]], LEAN)
    files = [NOTE, LEAN, RUST, "code/check_witness_marks.py", "code/check_phase_count.py", "code/guide_routes.py",
             "code/restore_snapshot.py", "code/check_round_prediction.py", "code/check_stack_projection.py",
             "code/external_imports.py", "code/check_lean_package.py"]
    return {"revision": graph["guide"]["repository_revision"], "guide_sha256": graph["guide"]["sha256"],
            "omega": audited, "external_revision": release["revision"], "external_credit": release["credit"],
            "external": external, "routes": routes, "lean_imports": native_imports,
            "local_sha256": {f: digest((root/f).read_bytes()) for f in files}}


def native_results(root, cache):
    host = root.parents[1]
    require((host/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "toolchain")
    axioms = declarations(root, LEAN, list(THEOREMS), "WitnessMarks", cache)
    rust_controls(RUST, TESTS)
    return {"axioms_by_declaration": axioms, "rust_tests": TESTS,
            "lean": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
            "rust": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()}


def replay(root, graph):
    with tempfile.TemporaryDirectory() as temp:
        cache = Path(temp)
        for module in MODULES:
            path = source_path(module)
            src = cache/path.removeprefix("lean4/")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(source_bytes(graph, path))
            subprocess.run(["lean", "--root", temp, "-o", str(src.with_suffix(".olean")), str(src)],
                           cwd=root.parents[1], env=dict(os.environ, LEAN_PATH=temp), check=True)
        return native_results(root, cache)


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root/RECORD).read_bytes())
    require(receipt["authority_effect"] == "None" and receipt["inputs"] == inputs(root, graph, sources), RECORD)
    run = receipt["native"]
    expected_axioms = {}
    for name in THEOREMS:
        axioms = ["Quot.sound", "propext"]
        if name in AXIOM_FREE:
            axioms = []
        elif name in PROPEXT_ONLY:
            axioms = ["propext"]
        expected_axioms["ComputationReview.WitnessMarks." + name] = axioms
    require(run["axioms_by_declaration"] == expected_axioms
            and run["rust_tests"] == TESTS and "4.33.0" in run["lean"], RECORD)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = list(map(json.loads, (ROOT/graph["source_inventory"]).read_bytes().splitlines()))
    receipt = {"authority_effect": "None", "inputs": inputs(ROOT, graph, sources), "native": replay(ROOT, graph)}
    validate(ROOT, graph, sources, receipt)
    if args.record:
        (ROOT/RECORD).write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(receipt == json.loads((ROOT/RECORD).read_bytes()), RECORD)
    print(f"{len(THEOREMS)} Lean declarations and {len(TESTS)} independent Rust controls passed.")


if __name__ == "__main__":
    main()
