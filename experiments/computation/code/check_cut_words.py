"""Check the fixed-width reader and its links to the frozen cut modules."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from check_lean_package import ROOT, require
from check_stack_projection import lean_dependencies, rust_controls

NOTE = "derivations/cut_words.md"
RECORD = "derivations/cut_words.json"
IMPORTS = "derivations/external_package_imports.jsonl"
LEAN = "code/CutWords.lean"
RUST = "code/cut_words.rs"
CHECKER = "code/check_cut_words.py"
PREFIX = "experiments/anthropic_math_ideas/vp-vnp/Nc/Cut/"
REVISION = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
MODULES = "Blocks Codes Defs Exact Facts Groups Play Rows Slp StartA StartB Units".split()
ROUTES = {"CMP-008": ["Units", "Codes"], "CMP-013": ["Units", "Codes", "Facts"],
          "CMP-022": ["Units", "Play", "Groups", "Exact"], "CMP-028": MODULES}
NAMES = ["distinguish_lengths", "recover_from_bits", "hidden_marker", "source_cutoff",
         "recover_from_units", "unit_collision", "exact_budget"]
TESTS = ["exact_unit_budget_for_all_words_through_eight_bits", "final_data_bit_can_look_like_the_marker",
         "sum_over_a_shared_index_preserves_the_equality_constraint"]
NAMESPACE = "ComputationReview.CutWords"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs(root, graph, rows):
    paths = {PREFIX + name + ".lean" for name in MODULES}
    require({key for key in rows if key.startswith(PREFIX)} == paths, "cut directory coverage")
    imports = {}
    for line in (root / IMPORTS).read_bytes().splitlines():
        entry = json.loads(line)
        module = entry["module"]
        if entry["package"] == "vp-vnp" and module.startswith("Nc.Cut."):
            name = module.removeprefix("Nc.Cut.")
            require(name not in imports and entry["authority_effect"] == "None", module)
            imports[name] = entry
    require(set(imports) == set(MODULES), "external import coverage")
    sources = {}
    for name in MODULES:
        row = rows[PREFIX + name + ".lean"]
        snapshot = row["git_snapshot"]
        require(snapshot["revision"] == REVISION and snapshot["path"] == "vp-vnp/Nc/Cut/" + name + ".lean"
                and sha(Path(row["location"])) == row["sha256"], name)
        require(row["authority_effect"] == "None" and row["review_status"] == "reviewed_in_full"
                and row["reviewed_ranges"] == [[1, row["line_count"]]] and NOTE in row["review_notes"]
                and imports[name]["source_id"] == row["id"], name)
        sources[name] = {"id": row["id"], "path": snapshot["path"], "sha256": row["sha256"],
                         "lines": row["line_count"], "imports": imports[name]["imports"],
                         "implicit_init": imports[name]["implicit_init"]}
    require(graph["cut_words"] == RECORD, RECORD)
    routed = {n["id"]: n for n in graph["nodes"] if "cut_words" in n.get("supplemental_evidence", {})}
    require(set(routed) == set(ROUTES), "cut node coverage")
    for node_id, names in ROUTES.items():
        node = routed[node_id]
        route = node["supplemental_evidence"]["cut_words"]
        require(route["review_note"] == NOTE and NOTE in node["review_notes"] and route["receipt"] == RECORD
                and route["authority_effect"] == "None"
                and route["source_refs"] == [sources[name]["id"] for name in names], node_id)
    files = [NOTE, LEAN, RUST, CHECKER, "code/check_stack_projection.py", "code/check_lean_package.py"]
    return {"external_revision": REVISION, "reviewed_modules": sources,
            "local_sha256": {path: sha(root / path) for path in files}}


def validate(root, graph, sources):
    out = json.loads((root / RECORD).read_bytes())
    require(out["inputs"] == inputs(root, graph, {r["path"]: r for r in sources}), RECORD)
    native = out["native"]
    require(native["rust_tests"] == TESTS and set(native["lean_axioms"]) == {NAMESPACE + "." + n for n in NAMES}
            and all(set(deps) <= {"propext", "Quot.sound"} for deps in native["lean_axioms"].values())
            and out["authority_effect"] == "None", "unit recovery receipts")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    bound = inputs(ROOT, graph, {r["path"]: r for r in sources})
    host = ROOT.parents[1]
    native = {"lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
              "lean_axioms": lean_dependencies(LEAN, NAMESPACE, NAMES, host),
              "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
              "rust_tests": TESTS}
    rust_controls(RUST, TESTS)
    out = {"authority_effect": "None", "inputs": bound, "native": native}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(out == json.loads((ROOT / RECORD).read_bytes()), "cut unit replay differs")
    print("Verified 12 external module readings, seven local Lean statements and three Rust tests.")


if __name__ == "__main__":
    main()
