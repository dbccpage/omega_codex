"""Verify the table-sum review, its pinned imports, and its local Lean and Rust replays."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_lean_package import ROOT, lean, require
from check_stack_projection import rust_controls

KEY = "table_sum"
NOTE = "derivations/table_sum.md"
RECORD = "derivations/table_sum.json"
LEAN = "code/TableSum.lean"
RUST = "code/table_sum.rs"
CHECKER = "code/check_table_sum.py"
PREFIX = "experiments/anthropic_math_ideas/eth/proof/machines/"
REV = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
STEPS = {"Stepped", "Comb", "Spec", "SideBasics", "Range"}
ROUTES = {"CMP-008", "CMP-013", "CMP-014", "CMP-018", "CMP-029"}
NAMESPACE = "ComputationReview.TableSum."
THEOREMS = ["same_readings", "every_entry", "scan_result", "exact_binary_query_budget", "work_balance"]
TESTS = ["every_single_entry_changes_the_answer", "missing_answer_and_zero_are_distinct",
         "table_order_and_machine_prices"]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def verified_bytes(row):
    raw = Path(row["location"]).read_bytes()
    require(digest(raw) == row["sha256"] and row["authority_effect"] == "None", row["path"])
    return raw


def inputs(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    by_id = {r["id"]: r for r in sources}
    note = (root / NOTE).read_text(encoding="utf8")
    anchors = re.findall(r"^\| `([\w.]+)` · `([\w.]+)` \|", note, re.M)
    by_module = {module: declaration for module, declaration in anchors}
    expected = {path for path in rows if path.startswith((PREFIX + "QueryMachines/", PREFIX + "Tower/"))}
    expected.update(PREFIX + "StepMachines/Prog/" + name + ".lean" for name in STEPS)
    paths = {module: PREFIX + module.replace(".", "/") + ".lean" for module in by_module}
    require(set(paths.values()) == expected and len(anchors) == len(expected) == 24, "reviewed modules")
    ledger = [json.loads(line) for line in (root / "derivations/external_package_imports.jsonl").read_bytes().splitlines()]
    bindings = {}
    for entry in ledger:
        mod = entry["module"]
        if entry["package"] != "eth" or mod not in paths:
            continue
        row = rows[paths[mod]]
        raw = verified_bytes(row)
        lines = raw.decode("utf-8-sig").splitlines()
        require(entry["source_id"] == row["id"] and entry["authority_effect"] == "None"
                and row["git_snapshot"]["revision"] == REV
                and row["git_snapshot"]["path"] == "eth/proof/machines/" + mod.replace(".", "/") + ".lean"
                and row["review_status"] == "reviewed_in_full" and NOTE in row["review_notes"]
                and row["reviewed_ranges"] == [[1, len(lines)]], mod)
        declared = [(i, m[1] or "", m[2]) for i, line in enumerate(lines, 1)
                    if (m := re.fullmatch(r"\s*(?:(public|private|meta)\s+)?import\s+([\w.]+)\s*", line))]
        require(declared == [(i["line"], i["qualifier"], i["module"]) for i in entry["imports"]], mod)
        require(all(i["target"] in by_id or i["target"].startswith("mathlib@") for i in entry["imports"]), mod)
        name = by_module[mod]
        anchor = [i for i, line in enumerate(lines, 1)
                  if re.search(r"\b(?:def|theorem|structure)\s+" + re.escape(name) + r"(?![\w.])", line)]
        require(len(anchor) == 1 and mod not in bindings, (mod, name, anchor))
        require(entry["in_solution_closure"] == (not mod.startswith("Tower.Toy.")), mod)
        bindings[mod] = {"source_id": row["id"], "sha256": row["sha256"], "lines": len(lines),
                         "declaration": name, "declaration_line": anchor[0],
                         "implicit_init": entry["implicit_init"], "imports": entry["imports"],
                         "in_solution_closure": entry["in_solution_closure"]}
    require(set(bindings) == set(paths), "missing import records")
    nodes = {n["id"]: n for n in graph["nodes"] if KEY in n.get("supplemental_evidence", {})}
    require(set(nodes) == ROUTES and graph[KEY] == RECORD, "table sum routes")
    covered = set()
    for node in nodes.values():
        route = node["supplemental_evidence"][KEY]
        refs = set(route["source_refs"])
        require(route["authority_effect"] == "None" and route["receipt"] == RECORD and
                route["review_note"] == NOTE and NOTE in node["review_notes"] and refs, node["id"])
        covered.update(refs)
    require(covered == {r["source_id"] for r in bindings.values()}, "source to node coverage")
    package = json.loads((root / graph["program_length_evidence"]).read_bytes())["package_import"]
    src = rows[package["source"]]
    artifact = by_id[package["olean"]["source_id"]]
    require(digest(verified_bytes(artifact)) == package["olean"]["sha256"], artifact["path"])
    require(package["module"] == "FromU0ToComputation.AlgorithmicComplexity"
            and package["direct_imports"] == [] and package["transitive_imports"] == [], "local Lean import")
    owned = [NOTE, LEAN, RUST, CHECKER, "code/check_lean_package.py", "code/check_stack_projection.py"]
    return {"revision": REV, "modules": bindings, "local_import": package,
            "local_import_source_sha256": digest(verified_bytes(src)),
            "files": {p: digest((root / p).read_bytes()) for p in owned}}


def replay(root, sources, bound):
    by_id = {s["id"]: s for s in sources}
    package = bound["local_import"]
    cache = Path(by_id[package["olean"]["source_id"]]["location"]).parents[1]
    proof = (root / LEAN).read_text(encoding="utf8")
    names = [NAMESPACE + name for name in THEOREMS]
    require(re.findall(r"^import ([\w.]+)$", proof, re.M) == [package["module"]]
            and re.findall(r"^theorem (\w+)", proof, re.M) == THEOREMS, LEAN)
    out = lean(proof + "\n" + "\n".join("#print axioms " + name for name in names), root.parents[1], cache)
    deps = {}
    for line in out.splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m is not None, line)
        deps[m[1]] = m[2].split(", ")
    require(list(deps) == names and all(set(ds) <= {"propext", "Quot.sound"} for ds in deps.values()), LEAN)
    rust_controls(RUST, TESTS)
    return {"lean_axioms": deps, "rust_tests": TESTS,
            "lean_version": subprocess.check_output(["lean", "--version"], cwd=root.parents[1], encoding="utf8").strip(),
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()}


def validate(root, graph, sources):
    record = json.loads((root / RECORD).read_bytes())
    require(record["authority_effect"] == "None" and record["inputs"] == inputs(root, graph, sources), RECORD)
    native = record["native"]
    require(native["rust_tests"] == TESTS and native["lean_axioms"] == {
        NAMESPACE + name: (["propext"] if name == "scan_result" else ["propext", "Quot.sound"])
        for name in THEOREMS}, "table sum proof scope")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    bound = inputs(ROOT, graph, sources)
    record = {"authority_effect": "None", "inputs": bound, "native": replay(ROOT, sources, bound)}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    require(record == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    validate(ROOT, graph, sources)
    print("Verified 24 source modules, five local Lean declarations, and three Rust tests.")
