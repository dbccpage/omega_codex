"""Bind the graph and width-reduction readings and replay the local weight comparison."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from check_lean_package import ROOT, require
from check_query_and_sat import UPSTREAM, binding
from check_stack_projection import lean_dependencies, rust_controls
from external_imports import checked_text, digest, header

KEY = "width_weights"
NOTE = "derivations/width_weights.md"
RECORD = "derivations/width_weights.json"
LEAN = "code/WidthWeights.lean"
RUST = "code/width_weights.rs"
BASE = "experiments/anthropic_math_ideas/eth/proof/"
GROUPS = ("consequences/Sat3Graph/", "consequences/FromPrinted/", "consequences/PrintedOrder/")
EXTRA = {"consequences/SplitCount/Width", "consequences/SplitSat/Leaf",
         "networks/Eight/Cor/Width", "networks/Eight/Cor/WidthProg", "networks/Eight/Cor/WidthDefs"}
NAMES = ["forced_iff", "chain_iff", "aux_seen", "aux_after_zeros", "first_middle_mark", "last_two_only",
         "triangle_needs_extra"]
TESTS = ["a_triangle_excludes_every_expanded_assignment_of_weight_three",
         "every_original_assignment_has_its_predicted_extensions"]
NS = "ComputationReview.WidthWeights"


def inputs(root, graph, sources):
    prior = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = {r["source_id"]: r for line in (root / prior["imports"]).read_bytes().splitlines()
              if (r := json.loads(line))["package"] == "eth"}
    modules = {}
    for row in sources:
        path = row["path"]
        if not path.startswith(BASE) or not path.endswith(".lean"):
            continue
        stem = path[len(BASE):-5]
        if not stem.startswith(GROUPS) and stem not in EXTRA:
            continue
        info = binding(row)
        require(info["revision"] == prior["revision"] == UPSTREAM and NOTE in row["review_notes"], path)
        focus = row["width_weight_review"]
        source = checked_text(row)
        lines = [i for i, line in enumerate(source.splitlines(), 1) if
                 re.match(r"^(?:def|theorem|abbrev) " + re.escape(focus["declaration"]) + r"\b", line)]
        entry = ledger[info["source_id"]]
        no_init, sites = header(source)
        require(len(lines) == 1 and focus["scope"] and entry["implicit_init"] == (not no_init)
                and sites == [(s["line"], s["qualifier"], s["module"]) for s in entry["imports"]], path)
        modules[path] = {**info, **focus, "declaration_line": lines[0],
                         **{k: entry[k] for k in ("module", "implicit_init", "imports", "in_solution_closure")}}
    require(len(modules) == 31, "width-reduction reading set")
    files = [LEAN, RUST, NOTE, "code/check_width_weights.py", "code/check_stack_projection.py",
             "code/check_lean_package.py", "code/check_query_and_sat.py", "code/external_imports.py"]
    return {"revision": UPSTREAM, "credit": prior["credit"], "external_toolchain": prior["packages"]["eth"]["toolchain"],
            "package_pins": prior["packages"]["eth"]["package_pins"], "modules": modules,
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root / RECORD).read_bytes())
    require(graph[KEY] == RECORD and receipt["authority_effect"] == "None"
            and receipt["inputs"] == inputs(root, graph, sources), RECORD)
    native = receipt["local_replay"]
    expected = {NS+"."+name: ([] if name in ("forced_iff", "triangle_needs_extra") else ["propext"]) for name in NAMES}
    require(native["axioms_by_declaration"] == expected and native["rust_tests"] == TESTS
            and native["lean_version"] == json.loads((root / graph["witness_queries"]).read_bytes())["local_replay"]["lean_version"], LEAN)
    expected_ids = {r["source_id"] for r in receipt["inputs"]["modules"].values()}
    seen = set()
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get(KEY)
        if route:
            ids = set(route["source_refs"])
            require(ids and ids <= expected_ids and ids <= set(node["source_refs"]) and route["authority_effect"] == "None"
                    and route["receipt"] == RECORD and route["review_note"] == NOTE and NOTE in node["review_notes"], node["id"])
            seen.update(ids)
    require(seen == expected_ids, RECORD)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    host = ROOT.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "toolchain")
    deps = lean_dependencies(LEAN, NS, NAMES, host)
    rust_controls(RUST, TESTS)
    native = {"axioms_by_declaration": deps, "rust_tests": TESTS,
              "lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
              "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()}
    receipt = {"authority_effect": "None", "inputs": inputs(ROOT, graph, sources), "local_replay": native}
    validate(ROOT, graph, sources, receipt)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(receipt == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    print(f"{len(receipt['inputs']['modules'])} source readings, {len(deps)} local Lean results, {len(TESTS)} Rust controls.")


if __name__ == "__main__":
    main()
