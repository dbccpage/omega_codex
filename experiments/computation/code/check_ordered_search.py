"""Check the pinned ETH 3-SAT reading and replay the local ordered-tree comparison."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_lean_package import ROOT, require
from check_stack_projection import lean_dependencies, rust_controls
from external_imports import checked_text, digest, header

PREFIX = "experiments/anthropic_math_ideas/eth/proof/threesat/"
REV = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
KEY = "ordered_search"
NOTE = "derivations/ordered_search.md"
RECORD = "derivations/ordered_search.json"
LEAN = "code/OrderedSearch.lean"
RUST = "code/ordered_search.rs"
NS = "ComputationReview.OrderedSearch"
NAMES = ["exhausted", "partition", "verdict", "visit_balance", "deferred_bound", "visit_bound", "sharp"]
TESTS = ["all_ordered_shapes_and_labels_through_six_leaves", "equal_leaf_answers_can_hide_different_work_and_counts",
         "the_first_positive_leaf_can_attain_the_depth_charge"]
ROUTES = {"CMP-008": ["Suffices.Defs", "ThreeSatOnTree.Defs", "Exits.Tested"],
          "CMP-013": ["Exits.Runs", "Suffices.Loop", "Printed.GroupingProcs", "Given.Networks"],
          "CMP-018": ["Enumerate.Defs", "Enumerate.Enumeration", "Suffices.Defs", "Printed.Count"]}


def inputs(root, graph, sources):
    ext = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    require(ext["revision"] == REV, "External package revision changed")
    ledger = {entry["module"]: entry for line in (root / ext["imports"]).read_bytes().splitlines()
              if (entry := json.loads(line))["package"] == "eth"}
    rows = sorted((r for r in sources if r["path"].startswith(PREFIX)), key=lambda r: r["path"])
    require(len(rows) == 45 and all(r["path"].endswith(".lean") for r in rows), PREFIX)
    modules = {}
    for row in rows:
        path = row["path"]
        module = path[len(PREFIX):-5].replace("/", ".")
        data = Path(row["location"]).read_bytes()
        snap = row["git_snapshot"]
        git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(snap["revision"] == REV and snap["path"] == path.split("anthropic_math_ideas/")[1]
                and snap["blob"] == git_blob, path)
        source = checked_text(row)
        lines = source.splitlines()
        review = row["ordered_search_review"]
        anchor = review["declaration"]
        pattern = r"^\s*(?:@\[[^\]]*\]\s*)?(?:public\s+|private\s+)?(?:def|theorem|structure)\s+" + re.escape(anchor) + r"\b"
        hits = [i for i, line in enumerate(lines, 1) if re.match(pattern, line)]
        require(len(hits) == 1 and len(lines) == row["line_count"] and row["review_status"] == "reviewed_in_full"
                and row["reviewed_ranges"] == [[1, len(lines)]] and NOTE in row["review_notes"] and review["scope"], path)
        prelude, sites = header(source)
        entry = ledger[module]
        require(entry["source_id"] == row["id"] and entry["implicit_init"] == (not prelude)
                and sites == [(s["line"], s["qualifier"], s["module"]) for s in entry["imports"]], module)
        modules[module] = {"source_id": row["id"], "upstream_path": snap["path"], "git_blob": git_blob,
                           "sha256": row["sha256"], "declaration_line": hits[0], "lines_read": [1, len(lines)],
                           **review, "imports": entry["imports"], "implicit_init": not prelude,
                           "in_solution_closure": entry["in_solution_closure"]}
    require(sum(m["in_solution_closure"] for m in modules.values()) == 17, PREFIX)
    files = [NOTE, LEAN, RUST, "code/check_ordered_search.py", "code/check_lean_package.py",
             "code/check_stack_projection.py", "code/external_imports.py"]
    return {"upstream": ext["upstream"], "credit": ext["credit"], "revision": REV, "modules": modules,
            "external_toolchain": ext["packages"]["eth"]["toolchain"], "package_pins": ext["packages"]["eth"]["package_pins"],
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}


def validate(root, graph, sources):
    record = json.loads((root / RECORD).read_bytes())
    require(record["authority_effect"] == "None" and graph[KEY] == RECORD and record["inputs"] == inputs(root, graph, sources), RECORD)
    native = record["local_replay"]
    require(list(native["lean_axioms"]) == [NS + "." + n for n in NAMES] and native["rust_tests"] == TESTS
            and all(set(deps) <= {"propext", "Quot.sound"} for deps in native["lean_axioms"].values()), RECORD)
    modules = record["inputs"]["modules"]
    for node in graph["nodes"]:
        selected = sorted(modules) if node["id"] == "CMP-029" else ROUTES.get(node["id"], [])
        route = node.get("supplemental_evidence", {}).get(KEY)
        if selected:
            ids = [modules[name]["source_id"] for name in selected]
            require(route["receipt"] == RECORD and route["review_note"] == NOTE and route["authority_effect"] == "None"
                    and route["source_refs"] == ids and set(ids) <= set(node["source_refs"]) and NOTE in node["review_notes"], node["id"])
            if node["id"] in ROUTES:
                edge, = [e for e in graph["edges"] if e["from"] == node["id"] and e["to"] == "CMP-029"]
                require(set(ids) <= set(edge["source_refs"]), node["id"])
        else:
            require(route is None, node["id"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    info = inputs(ROOT, graph, sources)
    host = ROOT.parents[1]
    pinned = (host / "lean-toolchain").read_text().strip()
    version = subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip()
    require(pinned == "leanprover/lean4:v4.33.0" and version.startswith("Lean (version 4.33.0,"), version)
    deps = lean_dependencies(LEAN, NS, NAMES, host)
    rust_controls(RUST, TESTS)
    native = {"toolchain": pinned, "lean_version": version, "lean_axioms": deps, "rust_tests": TESTS,
              "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
              "imports": "Implicit Lean Init. Rust standard library and test harness.",
              "scope": "Finite ordered trees. External ETH package read at its recorded revision."}
    result = {"authority_effect": "None", "inputs": info, "local_replay": native}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(result == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    validate(ROOT, graph, sources)
    print(f"{len(info['modules'])} source readings, {len(deps)} Lean theorems and {len(TESTS)} Rust controls checked.")


if __name__ == "__main__":
    main()
