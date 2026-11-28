"""Replay the clause preimage proof and the frozen 3-SAT decoder."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess

from check_lean_package import ROOT, lean, require
from check_query_and_sat import binding
from check_round_prediction import declarations
from check_stack_projection import rust_controls

KEY = "sat_input_fibers"
NOTE = "derivations/sat_input_fibers.md"
RECORD = "derivations/sat_input_fibers.json"
IMPORTS = "derivations/external_package_imports.jsonl"
PACKAGE = "experiments/anthropic_math_ideas/"
MACHINES = "eth/proof/machines/"
STEP = MACHINES + "StepMachines/"
REVISION = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
LEAN = "code/SatInputFibers.lean"
RUST = "code/sat_input_fibers.rs"
NAMES = ["exhaustive", "sound", "distinct_layouts", "layout_count", "body_membership", "body_count",
         "distinct_bodies", "short_tails"]
TESTS = ["all_decoded_fibers_through_sixteen_bits", "full_one_clause_fibers_and_raw_exceptions"]


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def inputs(root, graph, sources):
    items = {s["path"].removeprefix(PACKAGE): s for s in sources if s["path"].startswith(PACKAGE + MACHINES)}
    holder = Path(items[STEP + "Prog/Decode.lean"]["git_snapshot"]["repository"])
    tree = subprocess.check_output(["git", "-C", str(holder), "ls-tree", "-rz", REVISION, "--", MACHINES])
    blobs = {}
    for entry in tree.decode("utf8").rstrip("\0").split("\0"):
        meta, path = entry.split("\t")
        require(meta.startswith("100644 blob "), path)
        blobs[path] = meta.split()[-1]
    require(set(items) == set(blobs), "machine directory coverage")
    imports = {e["source_id"]: e for raw in (root / IMPORTS).read_bytes().splitlines()
               if (e := json.loads(raw))["package"] == "eth"}
    modules = {}
    for p, row in sorted(items.items()):
        info = binding(row)
        if git := row.get("git_snapshot"):
            require(info["git_blob"] == blobs[p] and info["revision"] == REVISION and git["path"] == p, p)
        data = Path(row["location"]).read_bytes()
        git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(git_blob == blobs[p] and row["authority_effect"] == "None", p)
        if p.startswith(STEP):
            require(NOTE in row["review_notes"] and row.get("review_scope"), p)
            entry = imports[row["id"]]
            require(entry["module"] == p[len(MACHINES):-5].replace("/", ".") and entry["authority_effect"] == "None", p)
            direct = [(i, found[1] or "", found[2]) for i, line in enumerate(data.decode("utf-8-sig").splitlines(), 1)
                      if (found := re.fullmatch(r"(?:(public) )?import ([\w.]+)", line))]
            require([(x["line"], x["qualifier"], x["module"]) for x in entry["imports"]] == direct, p)
            modules[p[len(STEP):-5]] = {**info, "module": entry["module"], "imports": entry["imports"],
                                         "implicit_init": entry["implicit_init"], "review": row["review_scope"]}
    files = [NOTE, LEAN, RUST, "code/check_sat_input_fibers.py", "code/check_lean_package.py",
             "code/check_query_and_sat.py", "code/check_round_prediction.py", "code/check_stack_projection.py"]
    return {"revision": REVISION, "machines_tree_files": len(items), "step_modules": modules,
            "local_sha256": {p: sha((root / p).read_bytes()) for p in files}}


def frozen_decoder(sources, host):
    texts = {}
    for s in sources:
        if s["path"] in {PACKAGE + STEP + "Prog/" + name + ".lean" for name in ("Chunks", "Decode")}:
            texts[Path(s["path"]).stem] = Path(s["location"]).read_text(encoding="utf-8-sig")

    def definition(module, name):
        start = texts[module].index("public def " + name + " ")
        end = texts[module].index("\n\n", start)
        return texts[module][start + len("public "):end]

    # The upstream width_eq theorem identifies the Mathlib Nat.size expression
    # with this core expression, including the zero-variable case.
    require("width n = (Nat.log2 (2 * n) + 1)" in texts["Decode"], "width_eq")
    source = """import Lean
namespace FrozenSat
local notation "ℕ" => Nat
abbrev NCNF := List (List (Nat × Bool))
def width (n : Nat) := Nat.log2 (2 * n) + 1
"""
    for module, name in [("Chunks", "toWord"), ("Chunks", "ofWord"), ("Chunks", "block"),
                         ("Decode", "slotDec"), ("Decode", "clauseDec"), ("Decode", "dec")]:
        source += definition(module, name) + "\n"
    source += """
def bits (s : String) := s.toList.map (· == '1')
theorem wire_examples :
    dec (bits "10010000") = (1, [[(0, true)]]) ∧
    dec (bits "100001001") = dec (bits "10010000") ∧
    dec (bits "10110000") = (1, [[(1, false)]]) ∧
    dec (bits "1") = dec (bits "10") := by decide
#print axioms wire_examples
def targets : List (Nat × NCNF) := [(1, [[(0, true)]]), (1, []), (1, [[]])]
def withOneVariable : List (List Bool) := [true] :: (List.range 12).flatMap fun len =>
  (List.range (2 ^ len)).map fun y => [true, false] ++ toWord len y
#eval targets.map fun f => withOneVariable.countP (fun x => dec x == f)
end FrozenSat
"""
    output = lean(source, host).strip().splitlines()
    require(len(output) == 2 and output[0].startswith("'FrozenSat.wire_examples' ") and
            output[1] == "[189, 64, 63]", str(output))
    return {"equations_and_controls_sha256": sha(source.encode()), "axiom_report": output[0],
            "n_one_counts": json.loads(output[1])}


def validate(root, graph, sources, receipt=None):
    saved = receipt if receipt is not None else json.loads((root / RECORD).read_bytes())
    info = inputs(root, graph, sources)
    require(graph[KEY] == RECORD and saved["authority_effect"] == "None" and saved["inputs"] == info, RECORD)
    covered = {x["source_id"] for x in info["step_modules"].values()}
    expected_nodes = {"CMP-004", "CMP-008", "CMP-013", "CMP-015", "CMP-018", "CMP-029"}
    require({n["id"] for n in graph["nodes"] if KEY in n.get("supplemental_evidence", {})} == expected_nodes, KEY)
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get(KEY)
        if route:
            refs = set(route["source_refs"])
            require(refs and refs <= covered and refs <= set(node["source_refs"]) and NOTE in node["review_notes"]
                    and route["review_note"] == NOTE and route["receipt"] == RECORD and route["authority_effect"] == "None",
                    node["id"])
            if node["id"] == "CMP-029":
                require(refs == covered, "ETH coverage")
    native = saved["local_replay"]
    require(set(native["axioms"]) == {"ComputationReview.SatInputFibers." + name for name in NAMES} and
            all(set(a) <= {"propext", "Quot.sound"} for a in native["axioms"].values()) and
            native["wire"]["axiom_report"] == "'FrozenSat.wire_examples' depends on axioms: [propext, Classical.choice, Quot.sound]" and
            native["rust_tests"] == TESTS and native["wire"]["n_one_counts"] == [189, 64, 63], RECORD)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    info = inputs(ROOT, graph, sources)
    host = ROOT.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "toolchain")
    native = {"lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
              "axioms": declarations(ROOT, LEAN, NAMES, "SatInputFibers"), "wire": frozen_decoder(sources, host),
              "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(), "rust_tests": TESTS}
    rust_controls(RUST, TESTS)
    receipt = {"authority_effect": "None", "inputs": info, "local_replay": native}
    validate(ROOT, graph, sources, receipt)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(receipt == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    print(f"{info['machines_tree_files']} machine source files, {len(info['step_modules'])} stepped modules, "
          "eight layout theorems, source decoder replay, two Rust controls.")


if __name__ == "__main__":
    main()
