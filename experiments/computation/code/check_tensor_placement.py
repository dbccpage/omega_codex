"""Check the external crossing sources, local tensor calculations and DAG routes."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from check_lean_package import ROOT, require
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest, header

KEY = "tensor_placement"
NOTE = "derivations/tensor_placement.md"
RECORD = "derivations/tensor_placement.json"
LEAN = "code/TensorPlacement.lean"
RUST = "code/tensor_placement.rs"
PREFIX = "experiments/anthropic_math_ideas/vp-vnp/"
REVISION = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
ALL_MODULES = (
    "Nc/Cross/Count",
    "Nc/Cross/Data",
    "Nc/Cross/Ident",
    "Nc/Cross/Inv",
    "Nc/Cross/Meix",
    "Nc/Cross/Near",
    "Nc/Cross/One",
    "Nc/Cross/Psi",
    "Nc/Cross/Split",
    "Nc/Plus/Interface",
    "Nc/Plus/UnitBits",
    "Nc/Price/Basic",
    "Nc/Price/BorderFew",
    "Nc/Price/BorderSum",
    "Nc/Price/Cover",
    "Nc/Price/Cross",
    "Nc/Price/Hyper",
    "Nc/Price/Law",
    "Nc/Price/LawF",
    "Nc/Price/Network",
    "Nc/Price/Norm",
    "Nc/Rate/Defs",
    "Ov/Core/Basic",
    "Ov/Core/Equi",
    "Ov/Core/Network",
    "Ov/Core/Spec",
    "Ov/Core/Tensor",
    "Ov/Core/Unit",
    "Ov/Core/Wire",
    "Ov/Duality/Abstract",
    "Ov/Duality/Cert",
    "Ov/Duality/Minimal",
    "Ov/Duality/PreSpec",
    "Paper/Crossing",
    "Paper/Extension",
    "Paper/Gauges",
    "Paper/Identity",
    "Paper/Prices",
    "Paper/States",
    "Paper/Tensors",
)
ROUTES = {
    "CMP-005": (
        "Ov/Core/Tensor",
        "Ov/Core/Basic",
        "Ov/Core/Equi",
        "Ov/Core/Network",
        "Ov/Core/Unit",
        "Ov/Core/Wire",
        "Nc/Price/Law",
        "Nc/Price/LawF",
        "Nc/Plus/Interface",
        "Paper/Tensors",
    ),
    "CMP-009": (
        "Nc/Plus/Interface",
        "Nc/Plus/UnitBits",
        "Ov/Duality/Minimal",
        "Paper/Tensors",
    ),
    "CMP-013": (
        "Ov/Core/Spec",
        "Ov/Duality/Abstract",
        "Ov/Duality/Cert",
        "Ov/Duality/PreSpec",
        "Nc/Price/Basic",
        "Nc/Price/Hyper",
        "Nc/Price/Cover",
        "Nc/Price/Norm",
        "Nc/Price/Network",
        "Nc/Rate/Defs",
        "Paper/Gauges",
        "Paper/Extension",
        "Paper/Prices",
    ),
    "CMP-018": (
        "Nc/Cross/Count",
        "Nc/Cross/Data",
        "Nc/Cross/Ident",
        "Nc/Cross/Inv",
        "Nc/Cross/Meix",
        "Nc/Cross/Near",
        "Nc/Cross/One",
        "Nc/Cross/Psi",
        "Nc/Cross/Split",
        "Paper/States",
        "Paper/Identity",
        "Paper/Crossing",
    ),
    "CMP-022": (
        "Ov/Core/Tensor",
        "Nc/Price/Cross",
        "Nc/Price/BorderSum",
        "Nc/Price/BorderFew",
        "Paper/Tensors",
        "Paper/Identity",
        "Paper/Crossing",
    ),
    "CMP-028": ALL_MODULES,
}
THEOREMS = (
    "span_spec",
    "crossing_rows",
    "along_wires",
    "four_factors",
    "three_factors_fail",
    "span_pad",
    "one_wire_separate",
    "one_wire_together",
    "empty_unit_readout",
    "energy_sum",
    "paired_energy",
    "odd_cutoff",
    "residue_control",
    "degree_eight",
    "middle_minors",
    "sum_coefficients",
)
PROPEXT_ONLY = {"crossing_rows", "empty_unit_readout", "degree_eight", "middle_minors", "sum_coefficients"}
TESTS = [
    "empty_present_word_requires_an_occupancy_bit",
    "integral_coefficients_and_field_ranks",
    "interleaving_is_injective_and_misses_states",
    "regrouping_the_same_entries_changes_the_factor_count",
]


def inputs(root, graph, sources):
    rows = {s["path"]: s for s in sources}
    release = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = (root / release["imports"]).read_bytes()
    require(digest(ledger) == release["imports_sha256"] and release["revision"] == REVISION, "external release")
    by_id = {e["source_id"]: e for e in map(json.loads, ledger.splitlines())}
    source_paths = {PREFIX + mod + ".lean" for mod in ALL_MODULES}
    require(source_paths == {p for p, r in rows.items() if NOTE in r["review_notes"]}, NOTE)
    audited = {}
    for mod in ALL_MODULES:
        path = PREFIX + mod + ".lean"
        row = rows[path]
        raw = Path(row["location"]).read_bytes()
        source = raw.decode("utf-8-sig")
        snap = row["git_snapshot"]
        git_blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + bytes([0]) + raw).hexdigest()
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1, row["line_count"]]]
                and len(source.splitlines()) == row["line_count"] and len(raw) == row["size_bytes"]
                and digest(raw) == row["sha256"] and row["tensor_placement_reading"].strip()
                and row["authority_effect"] == "None" and snap["revision"] == REVISION
                and snap["path"] == "vp-vnp/" + mod + ".lean" and snap["blob"] == git_blob, path)
        entry = by_id[row["id"]]
        prelude, direct = header(source)
        actual = [(e["line"], e["qualifier"], e["module"]) for e in entry["imports"]]
        require(entry["package"] == "vp-vnp" and entry["module"] == mod.replace("/", ".")
                and entry["authority_effect"] == "None" and entry["implicit_init"] == (not prelude)
                and actual == direct and all(e["target"] for e in entry["imports"]), mod)
        audited[mod] = {"id": row["id"], "sha256": row["sha256"], "lines": [1, row["line_count"]],
                        "reading": row["tensor_placement_reading"], "upstream_path": snap["path"],
                        "git_blob": git_blob, "imports": entry["imports"], "implicit_init": not prelude}
    routes = {}
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get(KEY)
        if route is None:
            continue
        key = node["id"]
        refs = sorted(audited[mod]["id"] for mod in ROUTES[key])
        require(route["source_refs"] == refs and set(refs) <= set(node["source_refs"])
                and route["receipt"] == RECORD and route["review_note"] == NOTE and NOTE in node["review_notes"]
                and route["scope"].strip() and route["authority_effect"] == "None", key)
        routes[key] = route
    require(set(routes) == set(ROUTES) and graph[KEY] == RECORD, KEY)
    prelude, direct = header((root / LEAN).read_text(encoding="utf8"))
    require(not prelude and direct == [(1, "", "Std")], LEAN)
    files = [NOTE, LEAN, RUST, "code/check_tensor_placement.py", "code/check_lean_package.py",
             "code/check_round_prediction.py", "code/check_stack_projection.py", "code/external_imports.py"]
    return {"guide_revision": graph["guide"]["repository_revision"], "guide_sha256": graph["guide"]["sha256"],
            "upstream": release["upstream"], "revision": REVISION, "credit": release["credit"],
            "external_imports_sha256": release["imports_sha256"], "modules": audited, "routes": routes,
            "local_imports": {"lean": ["Init", "Std"], "rust": ["std"]},
            "local_sha256": {f: digest((root / f).read_bytes()) for f in files}}


def native_results(root):
    host = root.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "toolchain")
    axioms = declarations(root, LEAN, list(THEOREMS), "TensorPlacement")
    rust_controls(RUST, TESTS)
    return {"axioms_by_declaration": axioms, "rust_tests": TESTS,
            "lean": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
            "rust": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
            "lean_sha256": digest((root / LEAN).read_bytes()), "rust_sha256": digest((root / RUST).read_bytes())}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root / RECORD).read_bytes())
    require(receipt["authority_effect"] == "None" and receipt["inputs"] == inputs(root, graph, sources), RECORD)
    run = receipt["native"]
    expected_axioms = {}
    for name in THEOREMS:
        axioms = ["Quot.sound", "propext"]
        if name == "residue_control":
            axioms = []
        elif name in PROPEXT_ONLY:
            axioms = ["propext"]
        elif name == "odd_cutoff":
            axioms = ["Classical.choice", "Quot.sound", "propext"]
        expected_axioms["ComputationReview.TensorPlacement." + name] = axioms
    require(run["axioms_by_declaration"] == expected_axioms and run["rust_tests"] == TESTS
            and run["lean"].startswith("Lean (version 4.33.0,") and run["rust"].startswith("rustc ")
            and run["lean_sha256"] == receipt["inputs"]["local_sha256"][LEAN]
            and run["rust_sha256"] == receipt["inputs"]["local_sha256"][RUST], RECORD)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = list(map(json.loads, (ROOT / graph["source_inventory"]).read_bytes().splitlines()))
    receipt = {"authority_effect": "None", "inputs": inputs(ROOT, graph, sources), "native": native_results(ROOT)}
    validate(ROOT, graph, sources, receipt)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(receipt == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    print(f"{len(THEOREMS)} Lean declarations and {len(TESTS)} Rust tests passed.")


if __name__ == "__main__":
    main()
