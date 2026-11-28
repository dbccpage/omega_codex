"""Check the two-line boundary example against the archived single-line census."""
import argparse
import hashlib
import json
import subprocess

from check_eth_statements import checked
from check_lean_package import ROOT, require
from check_stack_projection import lean_dependencies, rust_controls


RECORD = "derivations/erased_line_boundary.json"
NOTE = "derivations/erased_line_boundary.md"
LEAN = "code/ErasedLineBoundary.lean"
RUST = "code/erased_line_boundary.rs"
PROOFS = ["parallel_rows", "same_first_support", "second_color_obstruction"]
NAMESPACE = "ComputationReview.ErasedLineBoundary"
TESTS = ["two_removed_lines_determine_equality_or_inequality_with_multiplicity"]
PACKAGE = "experiments/computation/"
ERASURE = PACKAGE + "witnessed_difference_erasure/"
PROJECTION = "atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md"
CENSUS = ERASURE + "evidence/erasure_census.json"
PAPERS = [ERASURE + "paper.md", PACKAGE + "from_u0_to_computation/paper.md"]
SOURCES = [*PAPERS, PROJECTION, CENSUS, ERASURE + "packets/owe_51_packet.json",
           "lean4/Computation/BinaryCoding.lean", "lean4/Computation/SparseCountingCompiler.lean",
           "lean4/Computation/CountDerivLowerBounds.lean"]
NODES = ["CMP-004", "CMP-008", "CMP-009", "CMP-013", "CMP-015", "CMP-018", "CMP-024"]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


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


def validate(root, graph, sources):
    result = json.loads((root/RECORD).read_bytes())
    require(graph["erased_line_boundary"] == RECORD and result["inputs"] == inputs(root, graph, sources), RECORD)
    native = result["native"]
    require(native["lean"] == json.loads((root/graph["prediction_history_evidence"]).read_bytes())["lean_version"]
            and list(native["axioms"]) == [NAMESPACE+"."+name for name in PROOFS]
            and all(set(value) <= {"propext", "Quot.sound"} for value in native["axioms"].values())
            and native["rust_tests"] == TESTS, RECORD)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    host = ROOT.parents[1]
    lean = subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip()
    require((host/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0" and
            lean == json.loads((ROOT/graph["prediction_history_evidence"]).read_bytes())["lean_version"], lean)
    statement = inputs(ROOT, graph, sources)
    axioms = lean_dependencies(LEAN, NAMESPACE, PROOFS, host)
    rust_controls(RUST, TESTS)
    result = {"inputs": statement, "native": {"lean": lean, "axioms": axioms, "rust_tests": TESTS,
              "rust": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()}}
    if args.record:
        (ROOT/RECORD).write_text(json.dumps(result, ensure_ascii=False, indent=2)+"\n", encoding="utf8", newline="\n")
    require(result == validate(ROOT, graph, sources), RECORD)
    print("Checked 512 assignments at all 66 deletion pairs and three Boolean boundary theorems.")
