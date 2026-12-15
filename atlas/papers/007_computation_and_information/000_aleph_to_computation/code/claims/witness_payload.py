"""Domain checks for witness payload."""
from custody import digest
from custody import require
from support.grid_patterns import pinned_sources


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
