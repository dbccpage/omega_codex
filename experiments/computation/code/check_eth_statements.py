"""Verify the attribution, terms and complete source spans of the reviewed ETH statement modules."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from check_lean_package import ROOT, require


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def checked(row):
    raw = Path(row["location"]).read_bytes()
    require(sha(raw) == row["sha256"], row["path"])
    return raw


ETH_NOTE = "derivations/eth_statement_terms.md"
ETH_RECORD = "derivations/eth_statement_terms.json"
ETH_MODULES = ["CircuitLowerBoundInfinitelyOften", "CircuitLowerBound", "GraphProblems", "CountedInstance",
               "CliqueLevels", "Partition", "PiecesFromEightSquares", "Levels", "ClauseBound",
               "FixedWidthVariableBound", "CountKSat", "KSat", "UniformInK"]


ADDED_FILES = {
    "Network": "NetworkStatements", "StepMachine": "StepMachineStatements", "Pieces": "PiecesStatement",
    "EightSquare": "EightSquareStatement", "Given": "GivenStatement", "ParityChecks": "ParityChecksStatement",
    "PaperSentences": "PaperSentencesStatement",
}
FILES = {**{name: name+"Statement" for name in ETH_MODULES}, **ADDED_FILES}
LEAN = "code/CrossingReports.lean"
RUST = "code/crossing_reports.rs"
PROOFS = ["exact_messages", "positive_rectangle", "one_bit_uncrossing"]
TESTS = ["eight_square_cancellation_and_crossing", "independent_one_bit_messages_cannot_test_pair_equality",
         "interactive_equality_on_four_pairs_costs_three_public_bits"]


def eth_statements(root, sources):
    imports = {p["source_id"]:p for line in (root/"derivations/external_package_imports.jsonl").read_bytes().splitlines()
               if (p := json.loads(line))["package"] == "eth"}
    rows = {r["path"]:r for r in sources}
    result = {}
    for name, stem in FILES.items():
        path = "experiments/anthropic_math_ideas/eth/proof/statements/"+stem+".lean"
        row = rows[path]
        lines = checked(row).decode("utf-8-sig").splitlines()
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1,len(lines)]] and ETH_NOTE in row["review_notes"], path)
        anchor = row["eth_statement_anchor"]
        hits = [i for i,l in enumerate(lines,1) if l.startswith(anchor)]
        require(len(hits) == 1, anchor)
        imp = imports[row["id"]]
        require([l.removeprefix("public import ") for l in lines if l.startswith("public import ")]
                == [i["module"] for i in imp["imports"]], path)
        require(not any(re.match(r"^(?:(?:private|public|noncomputable)\s+)*(theorem|lemma|axiom)\s",l)
                        for l in lines), path)
        result[name] = {"id":row["id"], "sha256":row["sha256"], "lines":[1,len(lines)],
                        "anchor":anchor, "line":hits[0], "imports":imp["imports"],
                        "in_solution_closure":imp["in_solution_closure"]}
    paper = rows["experiments/computation/sources/google_cogentic/logrank_conjecture/paper.pdf"]
    require(sha(checked(paper)) == paper["sha256"] and paper["review_status"] == "reviewed_in_full"
            and paper["reviewed_pages"] == [[1,37]],paper["id"])
    protocol_source = {"id":paper["id"],"sha256":paper["sha256"],"git_revision":paper["repository_revision"],
                       "pages":[35,36],"credit":"Cogentic (Google Research), CC-BY-4.0, following Nisan and Wigderson","scope":"Nisan-Wigderson protocol model and row identification, Proposition A.3"}
    return {"protocol_source":protocol_source,"authority_effect":"None","credit":"Claude (Anthropic), Apache-2.0",
            "upstream_revision":"11b6c7e3c927df2658f513b6b68ea7f8929c62c5",
            "reviewed_sources":result,"note_sha256":sha((root/ETH_NOTE).read_bytes()),
            "local_sha256":{p:sha((root/p).read_bytes()) for p in
                            [LEAN,RUST,"code/check_eth_statements.py","code/check_stack_projection.py","code/check_lean_package.py"]}}


def native(graph):
    import subprocess
    from check_stack_projection import lean_dependencies, rust_controls
    host = ROOT.parents[1]
    version = subprocess.check_output(["lean","--version"],cwd=host,encoding="utf8").strip()
    require((host/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0"
            and version == json.loads((ROOT/graph["prediction_history_evidence"]).read_bytes())["lean_version"], version)
    axioms = lean_dependencies(LEAN,"ComputationReview.CrossingReports",PROOFS,host)
    rust_controls(RUST,TESTS)
    return {"lean":version,"axioms":axioms,"rust":subprocess.check_output(["rustc","--version"],encoding="utf8").strip(),
            "rust_checks":TESTS,"imports":["implicit Init","Rust standard library"]}


def validate(root, graph, sources):
    require(graph["eth_statement_terms"] == ETH_RECORD, ETH_RECORD)
    record = json.loads((root/ETH_RECORD).read_bytes())
    inputs = eth_statements(root,sources)
    require({k:v for k,v in record.items() if k!="native"} == inputs,"ETH statement bindings")
    actual = record["native"]
    require(list(actual["axioms"]) == ["ComputationReview.CrossingReports."+n for n in PROOFS]
            and all(set(deps) <= {"propext","Quot.sound"} for deps in actual["axioms"].values())
            and actual["rust_checks"] == TESTS,"crossing controls")
    node = next(n for n in graph["nodes"] if n["id"]=="CMP-029")
    ids = {v["id"] for v in inputs["reviewed_sources"].values()}
    require(ids <= set(node["source_refs"]) and
            ids == set(node["supplemental_evidence"]["eth_statement_terms"]["source_refs"]), node["id"])
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = [json.loads(l) for l in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    actual = native(graph)
    if args.record:
        record = {**eth_statements(ROOT,sources),"native":actual}
        (ROOT/ETH_RECORD).write_text(json.dumps(record,indent=2,ensure_ascii=False)+"\n",encoding="utf8",newline="\n")
    require(validate(ROOT,graph,sources)["native"] == actual,"stored native results differ")
    print("Checked",len(FILES),"external statement modules, three local Lean theorems and three Rust checks.")
