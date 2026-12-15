"""Domain checks for reach witnesses."""
from custody import digest
from custody import require
from pathlib import Path
import json
import re
import subprocess


RECORD = "derivations/reach_witness_evidence.json"


NOTE = "derivations/reach_witnesses.md"


LEAN = "code/ReachWitness.lean"


RUST = "code/reach_witness.rs"


TESTS = ["shortening_witnesses_replay", "unary_index_minimum", "shared_branch_versus_independent_choices"]


MODULES = ["LocalTableau", "Rewriting", "ReachCertificate", "CheckSearchCost",
           "PolyTimeClasses", "CertificateVerifier", "ErasingReach"]


FILES = [LEAN, RUST, "code/check_reach_witnesses.py", "code/check_lean_package.py"]


PREFIX = "ComputationReview.ReachWitness."


NAMES = ["bounded_moves", "quadratic_certificate", "suffix_acceptance", "reach_iff_short_witness",
         "late_rule_shortens", "minimum_unary_witness", "late_instance_bits", "composition_token_boundary",
         "run_prefix", "tableau_iff_finite_word", "shared_choice_obstruction"]


def reviewed_sources(rows):
    return {r["path"]: {"source_id": r["id"], "sha256": r["sha256"],
                         "spans": r["reach_witness_reading"]["spans"],
                         "scope": r["reach_witness_reading"]["scope"]}
            for r in rows if "reach_witness_reading" in r}


def lean_modules(rows):
    by_path = {r["path"]: r for r in rows}
    sources = {}
    prior = set()
    for name in MODULES:
        path = "lean4/Computation/" + name + ".lean"
        row = by_path[path]
        raw = Path(row["location"]).read_bytes()
        imports = re.findall(r"^import (\S+)", raw.decode("utf-8-sig"), re.M)
        require(digest(raw) == row["sha256"] and set(imports) <= prior, path)
        sources[name] = (raw, {"sha256": row["sha256"], "source_id": row["id"], "imports": imports})
        prior.add("Computation." + name)
    return sources


def validate(root, graph, rows):
    record = json.loads((root / graph["reach_witness_evidence"]).read_bytes())
    require(record["guide_revision"] == graph["guide"]["repository_revision"] and record["authority_effect"] == "None"
            and record["review_note"] == NOTE and record["sources"] == reviewed_sources(rows), "source bindings")
    for row in rows:
        if "reach_witness_reading" in row:
            for a,b in row["reach_witness_reading"]["spans"]:
                require(any(x <= a <= b <= y for x,y in row["reviewed_ranges"]), row["id"])
    require(record["local_sha256"] == {f:digest((root/f).read_bytes()) for f in FILES}, "replay source changed")
    require(record["lean_modules"] == {n:b for n,(_,b) in lean_modules(rows).items()}, "Lean dependency sources")
    require(set(record["rust_sources"]) == {"code/rust/src/spine/" + m + ".rs" for m in
            ("own_language", "check_search_cost", "certificate_verifier", "succession/local_tableau")}, "Rust inputs")
    linked = {n["id"]: n["supplemental_evidence"]["reach_witness"] for n in graph["nodes"]
              if "reach_witness" in n.get("supplemental_evidence", {})}
    require(set(linked) == {"CMP-007","CMP-008","CMP-013","CMP-014","CMP-015","CMP-016","CMP-022"} and
            all(e["receipt"] == RECORD and e["review_note"] == NOTE and e["authority_effect"] == "None"
                and e["scope"] for e in linked.values()), "node evidence")
    require(record["finite_inputs"] == {"shortening_systems":211, "starting_words":31,
            "reachable_triples":17669, "unary_minimum_pairs":169, "tableau_assignments_per_variant":2048,
            "shared_xor_models":0, "shared_xnor_models":4}, "finite controls")
    for path, value in record["rust_sources"].items():
        raw = subprocess.check_output(["git","-C",graph["source_root"],"show",record["guide_revision"]+":"+path])
        require(digest(raw) == value, path)
    reports = record["axioms_by_declaration"]
    require(set(reports) == {PREFIX+n for n in NAMES} and all(set(a) <= {"propext","Quot.sound"} for a in reports.values())
            and reports[PREFIX+"shared_choice_obstruction"] == [] and record["rust_tests"] == TESTS
            and record["finite_inputs"]["reachable_triples"] == 17669, "evidence coverage")
    return len(reports)
