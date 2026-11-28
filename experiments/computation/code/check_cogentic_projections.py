"""Bind two full readings and the independent local examples to the computation graph."""
import argparse
import json
import subprocess
from pathlib import Path

from check_lean_package import ROOT, require
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest

KEY = "cogentic_projections"
NOTE = "derivations/cogentic_projections.md"
RECORD = "derivations/cogentic_projections.json"
LEAN = "code/CogenticProjections.lean"
RUST = "code/cogentic_projections.rs"
FACT = "deterministic_factoring_l34"
NASH = "bimatrix_nash_equilibrium"
COUNTS = {FACT: 59, NASH: 41}
ROUTES = {"CMP-004": [NASH], "CMP-013": [FACT, NASH], "CMP-014": [NASH], "CMP-030": [FACT]}
THEOREMS = ["same_base_roots", "different_character_sums", "three_extension_roots",
            "one_order_is_insufficient", "nearest_and_bound", "midpoint_attains",
            "no_symmetric_odd_grid", "rounded_report_loses_threshold"]
TESTS = ["base_roots_do_not_fix_the_character_sum", "split_products_satisfy_the_squared_bound",
         "two_action_rounding_is_nearest_with_a_sharp_radius"]


def inputs(root, graph, sources):
    release = json.loads((root / "sources/google_cogentic_release.json").read_bytes())
    rows = {row["id"]: row for row in sources}
    files = {f["source_id"]: f for f in release["files"]}
    refs = {}
    for paper in release["papers"]:
        key = paper["id"]
        row = rows[paper["pdf_source"]]
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_pages"] == [[1, row["page_count"]]], key)
        if key in COUNTS:
            item = files[row["id"]]
            require(row["page_count"] == COUNTS[key] and NOTE in row["review_notes"]
                    and row["sha256"] == item["sha256"] == digest((root/item["local_path"]).read_bytes()), key)
            refs[key] = {"revision": release["revision"], "path": item["local_path"], "sha256": row["sha256"],
                         "id": row["id"], "pages": row["reviewed_pages"], "license": paper["license"],
                         "credit": paper["credit"]}
    require(len(release["papers"]) == 10 and sum(rows[p["pdf_source"]]["page_count"] for p in release["papers"]) == 389, KEY)
    origin = rows["SRC-2f5f7cf7e6f67eaf"]
    require(digest(Path(origin["location"]).read_bytes()) == origin["sha256"]
            and origin["credit"]["author"] == "Jeremy H. Carroll" and NOTE in origin["review_notes"], KEY)
    nodes = {n["id"]: n for n in graph["nodes"]}
    require(graph[KEY] == RECORD and {n["id"] for n in graph["nodes"] if KEY in n.get("supplemental_evidence", {})} == set(ROUTES), KEY)
    for node_id, papers in ROUTES.items():
        node = nodes[node_id]
        route = node["supplemental_evidence"][KEY]
        ids = [refs[p]["id"] for p in papers] + [origin["id"]]
        require(route["source_refs"] == ids and set(ids) <= set(node["source_refs"])
                and route["review_note"] == NOTE and NOTE in node["review_notes"]
                and route["receipt"] == RECORD and route["authority_effect"] == "None", node_id)
    local = [NOTE, LEAN, RUST, "code/check_cogentic_projections.py", "code/check_round_prediction.py",
             "code/check_stack_projection.py", "code/check_lean_package.py", "code/external_imports.py"]
    return {"projection_manuscript": {k: origin[k] for k in ("id", "path", "sha256", "credit")},
            "pdfs": refs, "local_sha256": {f: digest((root/f).read_bytes()) for f in local}}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root / RECORD).read_bytes())
    require(receipt["authority_effect"] == "None" and receipt["inputs"] == inputs(root, graph, sources), RECORD)
    run = receipt["local_replay"]
    require(set(run["axioms_by_declaration"]) == {"ComputationReview.CogenticProjections."+name for name in THEOREMS}
            and all(set(a) <= {"propext", "Quot.sound", "Classical.choice"} for a in run["axioms_by_declaration"].values())
            and run["rust_tests"] == TESTS and "4.33.0" in run["lean_version"], RECORD)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    rows = [json.loads(line) for line in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    bindings = inputs(ROOT, graph, rows)
    host = ROOT.parents[1]
    require((host/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "Lean toolchain")
    axioms = declarations(ROOT, LEAN, THEOREMS, "CogenticProjections")
    rust_controls(RUST, TESTS)
    receipt = {"authority_effect": "None", "inputs": bindings, "local_replay": {
        "lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
        "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
        "axioms_by_declaration": axioms, "rust_tests": TESTS}}
    validate(ROOT, graph, rows, receipt)
    if args.record:
        (ROOT/RECORD).write_text(json.dumps(receipt, ensure_ascii=False, indent=2)+"\n", encoding="utf8", newline="\n")
    else:
        require(receipt == json.loads((ROOT/RECORD).read_bytes()), RECORD)
    print("10 papers, 389 pages, 8 local Lean declarations, 3 independent Rust controls.")


if __name__ == "__main__":
    main()
