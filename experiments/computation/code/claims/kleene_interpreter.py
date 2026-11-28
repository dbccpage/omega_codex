"""Domain checks for kleene interpreter."""
from custody import digest, require
from pathlib import Path
import json
import re
import subprocess


LEAN = "code/KleeneInterpreter.lean"


RUST = "code/kleene_interpreter.rs"


MODULES = ["Computation.Rewriting", "WitnessedDifference.DiagonalFlip", "Computation.DiagonalHalting",
           "Computation.KleeneDeciders", "Computation.KleeneArithmetic"]


NOTE = "derivations/kleene_interpreter.md"


RECORD = "derivations/kleene_interpreter_evidence.json"


TESTS = ["constructors_and_nonzero_search_start", "depth_and_total_calls_price_different_resources",
         "numerical_pairs_cover_square_boundaries"]


def validate(root, graph, sources):
    record = json.loads((root / RECORD).read_bytes())
    require(graph["kleene_interpreter_evidence"] == RECORD and record["authority_effect"] == "None", RECORD)
    by_id = {r["id"]: r for r in sources}
    modules = {r["source_id"]: r for l in (root / "derivations/external_package_imports.jsonl").read_bytes().splitlines()
               if (r := json.loads(l))}
    require(set(record["local_sha256"]) == {LEAN, RUST, "code/check_kleene_interpreter.py"}, "local file coverage")
    for path, expected in record["local_sha256"].items():
        require(digest((root / path).read_bytes()) == expected, path)
    seen = set()
    for item in record["readings"]:
        row = by_id[item["source_id"]]
        raw = Path(row["location"]).read_bytes()
        lines = raw.decode("utf-8-sig").splitlines()
        require(row["path"] == item["path"] and row["id"] not in seen and
                digest(raw) == row["sha256"] == item["sha256"], row["path"])
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1, len(lines)]]
                and 1 <= item["line"] <= len(lines) and item["anchor"] in lines[item["line"]-1]
                and item["finding"] and item["credit"], row["id"])
        if row["id"] in modules:
            require(all(item[k] == modules[row["id"]][k] for k in ("module","imports","in_solution_closure")), row["id"])
        seen.add(row["id"])
    require(seen == {r["id"] for r in sources if NOTE in r["review_notes"]}, "review coverage")
    linked = {n["id"] for n in graph["nodes"] if "kleene_interpreter" in n.get("supplemental_evidence", {})}
    require(linked == set(record["node_refs"]), "node coverage")
    for node in graph["nodes"]:
        if node["id"] in linked:
            item = node["supplemental_evidence"]["kleene_interpreter"]
            require(item["review_note"] == NOTE and item["receipt"] == RECORD and item["authority_effect"] == "None"
                    and item["source_refs"] and set(item["source_refs"]).issubset(seen) and item["scope"], node["id"])
    native = record["native"]
    require(set(native["host_module_sha256"]) == set(MODULES) and record["host_revision"] == graph["guide"]["repository_revision"], "host")
    for name, expected in native["host_module_sha256"].items():
        path = "lean4/" + name.replace(".", "/") + ".lean"
        raw = subprocess.check_output(["git", "show", record["host_revision"] + ":" + path], cwd=root.parents[1])
        require(digest(raw) == expected, path)
    require(record["external_revision"] == json.loads((root / graph["external_complexity_evidence"]).read_bytes())["revision"], "external revision")
    local = (root / LEAN).read_text(encoding="utf8")
    require(re.findall(r"^import ([\w.]+)$", local, re.M) == [MODULES[-1]], "direct import")
    require(set(native["theorem_axioms"]) == {"ComputationReview.KleeneInterpreter." + n
            for n in re.findall(r"^theorem (\w+)", local, re.M)} and native["rust_tests"] == TESTS, "native coverage")
    check = native["paired_input_grid"]
    require(check["observations"] == 4320 == check["returned"] + check["height_cutoffs"], "grid dimensions")
    return record
