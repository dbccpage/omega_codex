"""Bind the Omega Codex readings and replay the gate classification and signed NAND."""
import argparse
from functools import lru_cache
import json
import re
import subprocess

from check_lean_package import ROOT, lean, require
from check_query_and_sat import binding
from check_stack_projection import lean_dependencies, rust_controls
from external_imports import checked_text, digest, header

KEY = "symmetric_gates"
NOTE = "derivations/symmetric_gates.md"
RECORD = "derivations/symmetric_gates.json"
LEAN = "code/SymmetricGates.lean"
RUST = "code/symmetric_gates.rs"
PATCH = "lean4/Computation/ParsimoniousPatchAlgebra.lean"
RECEIPTS = {
    "lean4/MirrorNonIdentification.lean": "01_pregenesis/lean_receipts/mirror_non_identification_verification.json",
    "lean4/TorsorAndOperations.lean": "01_pregenesis/evidence/lean_receipts/torsor_and_operations_verification.json",
    "lean4/ZeroEquivalence.lean": "01_pregenesis/lean_receipts/zero_equivalence_verification.json",
    "lean4/Computation/LocalReplacementObstructions.lean": "29_computation/evidence/lean_receipts/computation_local_replacement_obstructions_verification.json",
    PATCH: "29_computation/evidence/lean_receipts/computation_parsimonious_patch_algebra_verification.json",
}
NS = "ComputationReview.SymmetricGates"
AXIOMS = {
    "binary_classification": ["Quot.sound", "propext"], "signed_signed": [],
    "term_reads_one": ["Quot.sound", "propext"], "lift_spec": ["propext"],
    "lift_commutes": ["propext"], "lift_unique": [], "nand_fails_exchange": [], "relative_nand_reads_three": [], "no_three_port_checks": [],
}
TESTS = ["complete_binary_and_ternary_censuses", "every_three_port_projection_matches_the_unconstrained_relation",
         "three_signed_constraints_force_relative_nand"]


def inputs(root, graph, sources):
    revision = graph["guide"]["repository_revision"]
    rows = {row["path"]: row for row in sources}

    @lru_cache(maxsize=None)
    def blob(path):
        return subprocess.check_output(["git", "-C", graph["source_root"], "show", revision + ":" + path])

    modules = {}
    for path, suffix in RECEIPTS.items():
        row = rows[path]
        source = checked_text(row)
        info = binding(row)
        scope = row["symmetric_gate_review"]
        archive = "dag/derivations/" + suffix
        data = json.loads(blob(archive))
        require(NOTE in row["review_notes"] and scope["scope"] and data["verified"] is True
                and data["source"] == path and info["sha256"] == digest(blob(path)) == data["source_sha256"]
                and data["theorems_checked"] == len(data["dependencies"])
                and data["toolchain"] == "leanprover/lean4:v4.33.0", path)
        anchors = {}
        for name in scope["declarations"]:
            lines = [i for i, line in enumerate(source.splitlines(), 1) if re.match(r"^theorem " + re.escape(name) + r"\b", line)]
            require(len(lines) == 1 and name in data["dependencies"], name)
            anchors[name] = lines[0]
        _, sites = header(source)
        require(set(data["direct_imports"]) == {"lean4/" + m.replace(".", "/") + ".lean" for _, _, m in sites}
                and all(data["import_closure"][p] == h for p, h in data["direct_imports"].items()), path)
        for dep, expected in data["import_closure"].items():
            require(digest(blob(dep)) == expected, dep)
        modules[path] = {**info, **scope, "declaration_lines": anchors, "archive": archive,
                         "archive_sha256": digest(blob(archive)),
                         **{k: data[k] for k in ("direct_imports", "import_closure", "dependencies", "lean_version")}}
    section = "lean4/Computation/DifferencePatchAlgebra.lean"
    row = rows[section]
    path = "dag/derivations/29_computation/evidence/lean_receipts/computation_difference_patch_algebra_verification.json"
    archive = json.loads(blob(path))
    source = checked_text(row).splitlines()
    names = ["twoEdgeTree_boundary_iff", "twoEdgeTree_count_histogram"]
    require(all(any(lo <= i and hi >= j for lo, hi in row["reviewed_ranges"]) for i, j in [(870, 899)])
            and row["sha256"] == digest(blob(section)) == archive["source_sha256"] and archive["verified"]
            and archive["source"] == section and NOTE in row["review_notes"]
            and all(any(line.startswith("theorem " + name + " ") for line in source[869:899]) for name in names), section)
    modules[section] = {"source_id": row["id"], "sha256": row["sha256"], "section": [870, 899],
                        "archive": path, "archive_sha256": digest(blob(path)),
                        "declaration_dependencies": {name: archive["dependencies"][name] for name in names}}
    files = [NOTE, LEAN, RUST, "code/check_symmetric_gates.py", "code/check_lean_package.py",
             "code/check_query_and_sat.py", "code/check_stack_projection.py", "code/external_imports.py"]
    return {"guide_revision": revision, "credit": "Omega Codex, pinned project sources and their verification records",
            "modules": modules, "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}


def replay(root, graph, sources):
    host = root.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "toolchain")
    deps = lean_dependencies(LEAN, NS, list(AXIOMS), host)
    row = next(row for row in sources if row["path"] == PATCH)
    # Replay the literal upstream definition alongside the local reference convention.
    definition = "\n".join(checked_text(row).splitlines()[431:433])
    require(definition.startswith("def relOr3 "), PATCH)
    comparison = "\nnamespace SourceComparison\n" + definition + """
open ComputationReview.SymmetricGates
theorem relative_nand_source (r a b : Bool) : relOr3 r (!a) (!b) = liftGate nand r a b := by
  cases r <;> cases a <;> cases b <;> decide
end SourceComparison
#print axioms SourceComparison.relative_nand_source
"""
    output = lean((root / LEAN).read_text(encoding="utf8") + comparison, host).strip()
    require(output == "'SourceComparison.relative_nand_source' does not depend on any axioms", output)
    rust_controls(RUST, TESTS)
    return {"axioms_by_declaration": deps, "source_comparison": {"path": PATCH, "lines": [432, 433],
            "theorem": "SourceComparison.relative_nand_source", "axioms": []}, "rust_tests": TESTS,
            "lean_version": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root / RECORD).read_bytes())
    require(graph[KEY] == RECORD and receipt["authority_effect"] == "None"
            and receipt["inputs"] == inputs(root, graph, sources), RECORD)
    native = receipt["local_replay"]
    require(native["axioms_by_declaration"] == {NS + "." + k: v for k, v in AXIOMS.items()}
            and native["source_comparison"] == {"path": PATCH, "lines": [432, 433],
                "theorem": "SourceComparison.relative_nand_source", "axioms": []}
            and native["rust_tests"] == TESTS and native["lean_version"] ==
            json.loads((root / graph["width_weights"]).read_bytes())["local_replay"]["lean_version"], LEAN)
    ids = {m["source_id"] for m in receipt["inputs"]["modules"].values()}
    used = set()
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get(KEY)
        if route:
            links = set(route["source_refs"])
            require(links and links <= ids and links <= set(node["source_refs"]) and NOTE in node["review_notes"]
                    and route["receipt"] == RECORD and route["review_note"] == NOTE and route["authority_effect"] == "None", node["id"])
            used.update(links)
    require(used == ids, KEY)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    receipt = {"authority_effect": "None", "inputs": inputs(ROOT, graph, sources), "local_replay": replay(ROOT, graph, sources)}
    validate(ROOT, graph, sources, receipt)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf8", newline="\n")
    else:
        require(receipt == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    print("5 full readings and 1 section, 9 local theorems, 1 literal source comparison and 3 Rust controls.")


if __name__ == "__main__":
    main()
