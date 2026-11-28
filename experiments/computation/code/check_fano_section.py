"""Verify the Fano source reading, archived theorem receipt and local sign/reconstruction checks."""
import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check_lean_package import ROOT, require
from check_phase_count import imports, source_bytes, source_path
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest
from guide_routes import read_guide

NOTE = "derivations/fano_section.md"
RECORD = "derivations/fano_section.json"
LEAN = "code/FanoSection.lean"
RUST = "code/fano_section.rs"
CORE = "lean4/Computation/FanoRetractionAndMatchgates.lean"
PAPER = "atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md"
NODES = {"CMP-008", "CMP-009", "CMP-015", "CMP-016", "CMP-017", "CMP-018", "CMP-019", "CMP-022"}
THEOREMS = ["legal_iff_at_most_one", "signs_at_each_pole", "restore_ports", "all_five_codes_used"]
TESTS = ["a_section_can_select_either_sign_at_each_pole", "signed_counts_and_exact_recovery_at_both_poles"]


def inputs(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    core, paper = rows[CORE], rows[PAPER]
    for row in (core, paper):
        raw = Path(row["location"]).read_bytes()
        require(digest(raw) == row["sha256"] and row["review_status"] == "reviewed_in_full"
                and row["authority_effect"] == "None" and row["reviewed_ranges"] == [[1, row["line_count"]]]
                and len(raw.decode("utf-8-sig").splitlines()) == row["line_count"], row["path"])
    card = next(n for n in read_guide(graph, sources)["nodes"] if n["id"] == "DER-44983")
    artifacts = card["artifacts"]
    archive = source_bytes(graph, artifacts["receipt_json"])
    checked = json.loads(archive)
    raw = source_bytes(graph, CORE)
    closure = {path: source_bytes(graph, path) for path in checked["import_closure"]}
    closure[CORE] = raw
    depmap = {path: [source_path(m) for m in imports(data)] for path, data in closure.items()}
    hashes = {path: digest(data) for path, data in closure.items()}
    require(artifacts["lean_file"] == checked["source"] == CORE and checked["verified"] is True
            and checked["source_sha256"] == core["sha256"] == hashes[CORE]
            and checked["direct_imports"] == {d: hashes[d] for d in depmap[CORE]}
            and checked["import_closure"] == {d: h for d, h in hashes.items() if d != CORE}
            and set(checked["dependencies"]) == set(artifacts["lean_theorems"])
            and checked["theorems_checked"] == len(checked["dependencies"]) == 39
            and imports((root / LEAN).read_bytes()) == [artifacts["lean_module"]], "guide receipt")
    used = set()
    def follow(path):
        if path not in used:
            used.add(path)
            for dep in depmap[path]:
                follow(dep)
    follow(CORE)
    require(used == set(closure), "transitive Lean imports")
    require(NOTE in core["review_notes"] and core["fano_section_reading"].strip(), CORE)
    routes = {}
    for n in graph["nodes"]:
        route = n.get("supplemental_evidence", {}).get("fano_section")
        if route is not None:
            refs = sorted([core["id"], paper["id"]])
            require(route["source_refs"] == refs and set(refs) <= set(n["source_refs"])
                    and route["authority_effect"] == "None" and route["review_note"] == NOTE
                    and route["receipt"] == RECORD and NOTE in n["review_notes"] and route["scope"].strip(), n["id"])
            routes[n["id"]] = route
    require(set(routes) == NODES and graph["fano_section"] == RECORD, RECORD)
    files = [LEAN, RUST, NOTE, "code/check_fano_section.py", "code/check_phase_count.py",
             "code/check_round_prediction.py", "code/check_stack_projection.py", "code/check_lean_package.py",
             "code/external_imports.py", "code/guide_routes.py", "code/restore_snapshot.py"]
    return {"guide_revision": graph["guide"]["repository_revision"], "guide_sha256": graph["guide"]["sha256"],
            "source": {"id": core["id"], "path": CORE, "full_range": [1, core["line_count"]],
                       "reading": core["fano_section_reading"]},
            "comparison": {"id": paper["id"], "sha256": paper["sha256"], "credit": paper["credit"],
                           "path": PAPER, "sections": ["7.5", "7.6"]},
            "guide_card": card["id"], "archived_receipt": artifacts["receipt_json"], "archived_sha256": digest(archive),
            "archived_axioms": checked["dependencies"], "lean_dependencies": depmap, "lean_sha256": hashes,
            "implicit_init": True, "rust_imports": ["std"], "routes": routes,
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}


def native(root, graph, data):
    host = root.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "toolchain")
    with tempfile.TemporaryDirectory() as tmp:
        for path in TopologicalSorter(data["lean_dependencies"]).static_order():
            src = Path(tmp) / path.removeprefix("lean4/")
            src.parent.mkdir(parents=True, exist_ok=True)
            raw = source_bytes(graph, path)
            require(digest(raw) == data["lean_sha256"][path], path)
            src.write_bytes(raw)
            subprocess.run(["lean", "--root", tmp, "-o", str(src.with_suffix(".olean")), str(src)],
                           cwd=host, env=dict(os.environ, LEAN_PATH=tmp), check=True)
        axioms = declarations(root, LEAN, THEOREMS, "FanoSection", Path(tmp))
    rust_controls(RUST, TESTS)
    return {"lean": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
            "axioms": axioms, "rust": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
            "tests": TESTS, "lean_sha256": data["local_sha256"][LEAN], "rust_sha256": data["local_sha256"][RUST]}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root / RECORD).read_bytes())
    data = inputs(root, graph, sources)
    require(receipt["inputs"] == data and receipt["authority_effect"] == "None", RECORD)
    run = receipt["native"]
    require(run["tests"] == TESTS and run["lean"].startswith("Lean (version 4.33.0,")
            and run["rust"].startswith("rustc ") and run["lean_sha256"] == data["local_sha256"][LEAN]
            and run["rust_sha256"] == data["local_sha256"][RUST]
            and set(run["axioms"]) == {"ComputationReview.FanoSection." + n for n in THEOREMS}, RECORD)
    require(run["axioms"] == EXPECTED_AXIOMS, "native axiom census")


EXPECTED_AXIOMS = {
    "ComputationReview.FanoSection.legal_iff_at_most_one": [],
    "ComputationReview.FanoSection.signs_at_each_pole": [],
    "ComputationReview.FanoSection.restore_ports": ["propext"],
    "ComputationReview.FanoSection.all_five_codes_used": ["propext"],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = list(map(json.loads, (ROOT / graph["source_inventory"]).read_bytes().splitlines()))
    data = inputs(ROOT, graph, sources)
    receipt = {"authority_effect": "None", "inputs": data, "native": native(ROOT, graph, data)}
    validate(ROOT, graph, sources, receipt)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf8", newline="\n")
    else:
        require(receipt == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    print(f"{len(THEOREMS)} local Lean declarations, {len(TESTS)} Rust tests and 39 archived declarations checked.")


if __name__ == "__main__":
    main()
