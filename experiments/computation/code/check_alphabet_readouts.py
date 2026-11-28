"""Check the two chain observations and replay the frozen binary decoder equations."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import ROOT, lean, require
from check_query_and_sat import binding
from check_round_prediction import blob, declarations
from check_stack_projection import rust_controls
from external_imports import digest

KEY = "alphabet_readouts"
NOTE = "derivations/alphabet_readouts.md"
RECORD = "derivations/alphabet_readouts.json"
GENESIS = "lean4/GenesisComputation.lean"
PROFILE = "lean4/ProfilePreorderAndGenerator.lean"
ARCHIVE = "dag/derivations/01_pregenesis/evidence/lean_receipts/profile_preorder_and_generator_verification.json"
LEAN = "code/AlphabetReadouts.lean"
RUST = "code/alphabet_readouts.rs"
NAMES = ["left_boundary", "window_zero", "window_separates_iff", "five_vertex_comparison"]
TESTS = ["compare_both_chain_observations", "decoder_keeps_prefix_at_first_invalid_block"]
MODULES = ["PrimitiveDifference", "MirrorNonIdentification", "TorsorAndOperations", "ZeroEquivalence", "ProfilePreorderAndGenerator"]


def inputs(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    archive = blob(graph, ARCHIVE)
    archived = json.loads(archive)
    paths = {**archived["import_closure"], PROFILE: archived["source_sha256"], GENESIS: rows[GENESIS]["sha256"]}
    require(set(paths) == {GENESIS, *["lean4/" + name + ".lean" for name in MODULES]}, ARCHIVE)
    bindings = {p: binding(rows[p]) for p in paths}
    for p, expected in paths.items():
        require(digest(blob(graph, p)) == bindings[p]["sha256"] == expected, p)
    for p in [PROFILE, GENESIS]:
        require(NOTE in rows[p]["review_notes"], p)
    files = [NOTE, LEAN, RUST, "code/check_alphabet_readouts.py", "code/check_round_prediction.py",
             "code/check_query_and_sat.py", "code/check_stack_projection.py", "code/check_lean_package.py", "code/external_imports.py"]
    return {"guide_revision": graph["guide"]["repository_revision"], "source_bindings": bindings,
            "binary_source_imports": re.findall(r"^import (.+)$", blob(graph, GENESIS).decode("utf-8-sig"), re.M),
            "historical_profile_receipt": {"path": ARCHIVE, "sha256": digest(archive), "toolchain": archived["toolchain"]},
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}


def replay(root, graph):
    host = root.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "toolchain")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in MODULES:
            source = work / (module + ".lean")
            source.write_bytes(blob(graph, "lean4/" + source.name))
            subprocess.run(["lean", "--root", tmp, "-o", str(source.with_suffix(".olean")), str(source)],
                           cwd=host, env=env, check=True)
        axioms = declarations(root, LEAN, NAMES, "AlphabetReadouts", work)

    legacy = blob(graph, GENESIS).decode("utf-8-sig")
    start = legacy.index("def decodeFuel (")
    end = legacy.index("/-- Decode a binary word.", start)
    equations = legacy[start:end].strip()
    # Keep the original recursion verbatim. The finite enumeration and width
    # are explicit parameters of this two-index specialization.
    decoder = """import Lean
namespace TwoIndices
local notation "ℕ" => Nat
abbrev α := Fin 2
def dec1 (c : List Bool) : Option α :=
  (List.finRange 2).find? (fun i => List.ofFn (fun j : Fin 2 => i.val.testBit j.val) == c)
"""
    decoder += equations + """
theorem prefix_collision :
    decodeFuel 2 4 [false,false,false,true] = [(0 : Fin 2)] ∧
    decodeFuel 2 2 [false,false] = [(0 : Fin 2)] := by decide
#print axioms prefix_collision
end TwoIndices
"""
    result = lean(decoder, host).strip()
    require(result == "'TwoIndices.prefix_collision' depends on axioms: [propext]", result)
    rust_controls(RUST, TESTS)
    return {"lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
            "axioms_by_declaration": {**axioms, "TwoIndices.prefix_collision": ["propext"]},
            "decoder_equations_sha256": digest(equations.encode("utf8")), "rust_tests": TESTS}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root / RECORD).read_bytes())
    info = inputs(root, graph, sources)
    require(graph[KEY] == RECORD and receipt["authority_effect"] == "None" and receipt["inputs"] == info, RECORD)
    native = receipt["local_replay"]
    require(set(native["axioms_by_declaration"]) ==
            {"TwoIndices.prefix_collision", *["ComputationReview.AlphabetReadouts." + n for n in NAMES]} and
            all(set(deps) <= {"propext", "Quot.sound", "Classical.choice"} for deps in native["axioms_by_declaration"].values())
            and native["axioms_by_declaration"]["TwoIndices.prefix_collision"] == ["propext"] and native["rust_tests"] == TESTS, RECORD)
    refs = {info["source_bindings"][p]["source_id"] for p in (PROFILE, GENESIS)}
    seen = set()
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get(KEY)
        if route:
            links = set(route["source_refs"])
            require(links and links <= refs and links <= set(node["source_refs"]) and NOTE in node["review_notes"]
                    and route["receipt"] == RECORD and route["review_note"] == NOTE and route["authority_effect"] == "None", node["id"])
            seen.update(links)
    require(seen == refs, KEY)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    receipt = {"authority_effect": "None", "inputs": inputs(ROOT, graph, sources), "local_replay": replay(ROOT, graph)}
    validate(ROOT, graph, sources, receipt)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(receipt == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    print("Both frozen sources, five Lean results and two Rust controls checked.")


if __name__ == "__main__":
    main()
