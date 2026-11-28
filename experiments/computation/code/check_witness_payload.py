"""Check the verifier's imported machine hypotheses and the local payload projection."""

import json
import subprocess

from check_grid_patterns import pinned_sources
from check_lean_package import ROOT, require
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest

NOTE = "derivations/witness_payload.md"
RECORD = "derivations/witness_payload.json"
LEAN = "code/WitnessPayload.lean"
RUST = "code/witness_payload.rs"
MODULES = ["Eight/Cor/Defs", "Eight/Cor/NSETHDefs", "Eight/Cor/NSETH",
           "Eight/ViaGrouping/CorDefs2", "Eight/ViaGrouping/CorNSETH"]
ROUTES = {
    "CMP-009": ["Eight/Cor/Defs", "Eight/Cor/NSETH"],
    "CMP-013": ["Eight/Cor/NSETHDefs", "Eight/ViaGrouping/CorNSETH"],
    "CMP-015": MODULES,
    "CMP-029": MODULES,
}
THEOREMS = ["unpack", "payload_readout", "wire_length", "no_frame_length_decoder"]
EXPECTED = {name: ["Quot.sound", "propext"] for name in THEOREMS}
TESTS = ["framed_words", "same_literals_different_readers"]


def inputs(root, graph, sources):
    readings, attribution = pinned_sources(root, graph, sources, MODULES, NOTE, "verifier_reading")
    routes = {}
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get("witness_payload")
        key = node["id"]
        if key not in ROUTES:
            require(route is None, key)
            continue
        ids = sorted(readings[m]["id"] for m in ROUTES[key])
        require(isinstance(route, dict) and route["source_refs"] == ids and set(ids) <= set(node["source_refs"])
                and NOTE in node["review_notes"] and route["review_note"] == NOTE and route["receipt"] == RECORD
                and route["authority_effect"] == "None" and route["scope"].strip(), key)
        routes[key] = route
    require(set(routes) == set(ROUTES) and graph["witness_payload"] == RECORD, RECORD)
    files = [NOTE, LEAN, RUST, "code/check_witness_payload.py", "code/check_grid_patterns.py",
             "code/external_imports.py", "code/check_lean_package.py", "code/check_round_prediction.py",
             "code/check_stack_projection.py"]
    return {**attribution, "sources": readings, "routes": routes,
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}


def replay(root):
    axioms = declarations(root, LEAN, THEOREMS, "WitnessPayload")
    rust_controls(RUST, TESTS)
    return {"axioms": axioms, "tests": TESTS,
            "lean": subprocess.check_output(["lean","--version"], cwd=root.parents[1], encoding="utf8").strip(),
            "rust": subprocess.check_output(["rustc","--version"], encoding="utf8").strip(),
            "lean_sha256": digest((root/LEAN).read_bytes()), "rust_sha256": digest((root/RUST).read_bytes())}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root / RECORD).read_bytes())
    refs = inputs(root, graph, sources)
    require(receipt["inputs"] == refs and receipt["authority_effect"] == "None", RECORD)
    native = receipt["native"]
    require(native["axioms"] == {"ComputationReview.WitnessPayload." + k: v for k, v in EXPECTED.items()}
            and native["tests"] == TESTS and native["lean"].startswith("Lean (version 4.33.0,")
            and native["rust"].startswith("rustc ") and native["lean_sha256"] == refs["local_sha256"][LEAN]
            and native["rust_sha256"] == refs["local_sha256"][RUST], "payload native checks")


if __name__ == "__main__":
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = list(map(json.loads, (ROOT / graph["source_inventory"]).read_bytes().splitlines()))
    validate(ROOT, graph, rows)
    require(replay(ROOT) == json.loads((ROOT/RECORD).read_bytes())["native"], "native replay differs")
    print("Verified five source readings, four Lean statements and two Rust tests.")
