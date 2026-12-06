"""Domain checks for erased line boundary."""
from custody import digest
from custody import require
from support.eth_statements import checked
import json


RECORD = "derivations/erased_line_boundary.json"


NOTE = "derivations/erased_line_boundary.md"


LEAN = "code/ErasedLineBoundary.lean"


RUST = "code/erased_line_boundary.rs"


PACKAGE = "experiments/computation/"


ERASURE = PACKAGE + "witnessed_difference_erasure/"


PROJECTION = "atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md"


CENSUS = ERASURE + "evidence/erasure_census.json"


PAPERS = [ERASURE + "paper.md", PACKAGE + "from_u0_to_computation/paper.md"]


SOURCES = [*PAPERS, PROJECTION, CENSUS, ERASURE + "packets/owe_51_packet.json",
           "lean4/Computation/BinaryCoding.lean", "lean4/Computation/SparseCountingCompiler.lean",
           "lean4/Computation/CountDerivLowerBounds.lean"]


NODES = ["CMP-004", "CMP-008", "CMP-009", "CMP-013", "CMP-015", "CMP-018", "CMP-024"]


def inputs(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    raw = {path: checked(rows[path]) for path in SOURCES}
    for path in PAPERS:
        row = rows[path]
        require(row["review_status"] == "reviewed_in_full" and NOTE in row["review_notes"]
                and row["reviewed_ranges"] == [[1, len(raw[path].decode("utf8").splitlines())]], path)
    census = json.loads(raw[CENSUS])["ag23_analysis"]
    require(census["intersecting_double_deletion_parsimonious_eq3_count"] == 54 and
            census["parallel_double_deletion_count"] == 12 and
            census["parallel_double_deletion_sample"]["boundary_li_multiplicities"] ==
            {"(0, 0, 0)": 6, "(1, 1, 1)": 6}, CENSUS)
    modules = json.loads((root/graph["quantum_package_evidence"]).read_bytes())["modules"]
    declarations = [deps for m in modules.values() for deps in m.get("axioms_by_declaration", {}).values()]
    require((len(declarations), sum(not deps for deps in declarations)) == (484, 98), "package census")
    attached = {}
    for node in graph["nodes"]:
        evidence = node.get("supplemental_evidence", {}).get("erased_line_boundary")
        if evidence is not None:
            require(evidence["receipt"] == RECORD and evidence["review_note"] == NOTE
                    and evidence["authority_effect"] == "None" and evidence["scope"]
                    and set(evidence["source_refs"]) <= set(node["source_refs"]), node["id"])
            attached[node["id"]] = evidence
    require(list(attached) == NODES, "manuscript reading routes")
    files = [NOTE, LEAN, RUST, "code/check_erased_line_boundary.py"]
    return {"sources": {p: digest(raw[p]) for p in SOURCES},
            "local_sha256": {p: digest((root/p).read_bytes()) for p in files},
            "case_order": ["00", "01", "10", "11"],
            "intersecting": {"pairs": 54, "extensions": [1, 0, 0, 1]},
            "parallel": {"pairs": 12, "extensions": [0, 6, 6, 0]},
            "node_routes": attached, "authority_effect": "None"}
