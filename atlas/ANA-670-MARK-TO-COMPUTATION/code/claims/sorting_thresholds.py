"""Domain checks for sorting thresholds."""
from custody import digest
from custody import require
from pathlib import Path
from support.guide_routes import read_guide
from support.sorting_thresholds import archive
import json


NOTE = "derivations/sorting_thresholds.md"


RECORD = "derivations/sorting_thresholds.json"


SOURCE = "lean4/Computation/SortingNetworkObstructions.lean"


LEAN = "code/SortingThresholds.lean"


RUST = "code/sorting_thresholds.rs"


MUTATION = "dag/derivations/integration/verification/evidence/gated_execution_receipts/test_sorting_network_obstructions_mutations.json"


ROUTES = {
    "CMP-006": "Thresholding sends each minimum/maximum comparator to Boolean AND/OR and commutes with execution.",
    "CMP-009": "Cuts 1 and 3 hide the descent (2,1). A Boolean checker fixing a scratch wire misses an attainable failed run.",
    "CMP-013": "All adjacent descents force q−1 fixed cuts for q≥1. The separate four-wire comparator minimum counts gates.",
}


HOST = ["Quot.sound", "propext"]


def inputs(root, graph, sources):
    guide = read_guide(graph, sources)
    node = next(n for n in guide["nodes"] if n["id"] == "DER-211")
    rev = graph["guide"]["repository_revision"]
    row = next(r for r in sources if r["path"] == SOURCE)
    raw = Path(row["location"]).read_bytes()
    src_hash = digest(raw)
    lines = raw.decode("utf-8-sig").splitlines()
    require(row["sha256"] == src_hash and row["line_count"] == len(lines) == 615
            and row["repository_revision"] == rev and row["size_bytes"] == len(raw)
            and row["authority_effect"] == "None" and row["review_status"] == "reviewed_in_full"
            and row["reviewed_ranges"] == [[1, 615]] and NOTE in row["review_notes"], SOURCE)
    require(node["holds_on"] == ["S0_lean_core_host"] and node["artifacts"]["lean_file"] == SOURCE,
            "DER-211 terms and source")
    proof_path = node["artifacts"]["receipt_json"]
    proof_bytes = archive(graph, rev, proof_path)
    proof = json.loads(proof_bytes)
    require(proof["verified"] and proof["source_sha256"] == src_hash and proof["source"] == SOURCE
            and proof["direct_imports"] == {} and proof["toolchain"] == "leanprover/lean4:v4.33.0"
            and proof["theorems_checked"] == len(proof["dependencies"]) == 48, proof_path)
    anchors = {}
    for name in ["zero_one_principle", "adjacent_necessary", "min_size_four", "mirror_sorts", "checkOn_sound"]:
        match = [i for i, line in enumerate(lines, 1) if line.startswith("theorem " + name + " ")]
        require(len(match) == 1 and sorted(proof["dependencies"][name]) == HOST, name)
        anchors[name] = {"line": match[0], "axioms": HOST}
    mutation_bytes = archive(graph, rev, MUTATION)
    mutation = json.loads(mutation_bytes)
    require(mutation["bound_sha256"][SOURCE] == src_hash and mutation["result"] == "PASS"
            and mutation["nodes"] == ["DER-211"] and mutation["tests_run"] == 2
            and mutation["errors"] == mutation["failures"] == mutation["skipped"] == 0
            and mutation["environment"] == {"OMEGA_TEST_LEAN_MUTATIONS": "1"}, MUTATION)
    routes = {}
    for n in graph["nodes"]:
        key = n["id"]
        route = n.get("supplemental_evidence", {}).get("sorting_thresholds")
        if key not in ROUTES:
            require(route is None, key)
            continue
        expected = {"scope": ROUTES[key], "authority_effect": "None", "review_note": NOTE,
                    "receipt": RECORD, "source_refs": [row["id"]]}
        require(route == expected and row["id"] in n["source_refs"] and NOTE in n["review_notes"], key)
        routes[key] = expected
    require(set(routes) == set(ROUTES) and graph["sorting_thresholds"] == RECORD, RECORD)
    files = [NOTE, LEAN, RUST, "code/check_sorting_thresholds.py", "code/check_round_prediction.py",
             "code/check_stack_projection.py", "code/guide_routes.py", "code/external_imports.py", "code/check_lean_package.py"]
    return {"guide_node": node["id"], "guide_sha256": graph["guide"]["sha256"], "revision": rev,
            "source": SOURCE, "source_id": row["id"], "source_sha256": src_hash, "source_lines": [1,len(lines)],
            "source_imports": "implicit Init", "source_theorems": anchors, "terms": node["holds_on"],
            "legacy_revision": "8050c66900899771766f33e8f5fdd200b7dd9120", "routes": routes,
            "archived_lean": {"path": proof_path, "sha256": digest(proof_bytes), "checked": 48, "compiler": proof["lean_version"]},
            "archived_python_mutations": {"path": MUTATION, "sha256": digest(mutation_bytes),
                                          "execution_at": mutation["commit"], "command": mutation["command"], "tests_run": 2},
            "local_sha256": {p: digest((root/p).read_bytes()) for p in files}}
