"""Domain checks for task completion."""
from custody import digest
from custody import require
from pathlib import Path
import json
import re


NOTE = "derivations/task_completion.md"


RECORD = "derivations/task_completion_evidence.json"


LEAN = "code/TaskCompletion.lean"


RUST = "code/task_completion.rs"


MODULE = "FromU0ToComputation.CombinatorAndReversibleBasis"


TESTS = ["acceptable_outputs_need_a_menu_hitting_every_state", "minimum_matches_exhaustive_encoders", "negation_gadget_counts_both_boundaries",
         "packet_control_retains_successor_and_can_lose_the_old_mark",
         "retaining_a_copy_changes_interference", "same_report_can_have_different_tasks",
         "triangle_prices_a_shared_code"]


WORKERS = {"exact_qi_circuit_replay.py": "quantum_bridge_receipt.json",
           "toffoli_and_ski_check.py": "combinator_reversible_receipt.json",
           "erasure_census.py": "erasure_census.json"}


def validate(root, graph, sources):
    record = json.loads((root / RECORD).read_bytes())
    require(graph["task_completion_evidence"] == RECORD and record["authority_effect"] == "None", RECORD)
    by_id = {row["id"]: row for row in sources}
    require(set(record["local_sha256"]) == {LEAN, RUST, "code/check_task_completion.py"}, "local files")
    for path, expected in record["local_sha256"].items():
        require(digest((root / path).read_bytes()) == expected, path)
    modules = {r["source_id"]: r for line in (root / "derivations/external_package_imports.jsonl").read_bytes().splitlines()
               if (r := json.loads(line))}
    seen = set()
    for item in record["readings"]:
        row = by_id[item["source_id"]]
        raw = Path(row["location"]).read_bytes()
        lines = raw.decode("utf-8-sig").splitlines()
        require(row["id"] not in seen and row["path"] == item["path"] and
                digest(raw) == item["sha256"] == row["sha256"], row["path"])
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1, len(lines)]] and
                1 <= item["line"] <= len(lines) and item["anchor"] in lines[item["line"] - 1] and item["finding"], row["path"])
        if row["id"] in modules:
            require(all(item[k] == modules[row["id"]][k] for k in ("module", "in_solution_closure")), "module")
        seen.add(row["id"])
    older = json.loads((root / graph["program_length_evidence"]).read_bytes())["bytecode_comparison"]["caches"]
    for cache_id in record["cache_reviews"]:
        row = by_id[cache_id]
        item = next(c for c in older if c["cache_id"] == cache_id)
        require(row["reviewed_bytes"] == [[0, row["size_bytes"]]] and row["review_status"] == "reviewed_in_full"
                and row["compiled_source_id"] == item["source_id"] and item["source_id"] in seen
                and digest(Path(row["location"]).read_bytes()) == row["sha256"] == item["cache_sha256"], cache_id)
        seen.add(cache_id)
    plan = record["plan_excerpt"]
    row = by_id[plan["source_id"]]
    require(row["sha256"] == plan["sha256"] and all(any(a <= lo <= hi <= b for a, b in row["reviewed_ranges"])
            for lo, hi in plan["ranges"]), "plan excerpt")
    require({r["id"] for r in sources if NOTE in r["review_notes"]} == seen | {row["id"]}, "review coverage")
    linked = {n["id"] for n in graph["nodes"] if "task_completion" in n.get("supplemental_evidence", {})}
    require(linked == set(record["node_refs"]), "DAG coverage")
    for n in graph["nodes"]:
        if n["id"] in linked:
            link = n["supplemental_evidence"]["task_completion"]
            require(link["review_note"] == NOTE and link["receipt"] == RECORD and link["authority_effect"] == "None"
                    and link["scope"] and link["source_refs"], n["id"])
    package = json.loads((root / graph["quantum_package_evidence"]).read_bytes())
    info = record["package_import"]
    module = package["modules"][MODULE]
    local = (root / LEAN).read_text(encoding="utf8")
    require(re.findall(r"^import ([\w.]+)$", local, re.M) == [MODULE] and info["module"] == MODULE
            and all(module[k] == info[k] for k in ("source", "direct_imports", "transitive_imports"))
            and record["lean_version"] == package["lean_version"], MODULE)
    cache = by_id[info["olean"]["source_id"]]
    require(cache["path"].endswith("/CombinatorAndReversibleBasis.olean")
            and package["checked_sources_and_artifacts"][cache["path"]] == info["olean"], "cache")
    require(set(record["theorem_axioms"]) == {"TaskCompletion." + n for n in re.findall(r"^theorem (\w+)", local, re.M)}
            and record["rust_tests"] == TESTS, "native coverage")
    require(record["external_revision"] == json.loads((root / graph["external_complexity_evidence"]).read_bytes())["revision"],
            "ETH revision")
    require(set(record["worker_outputs"]) == set(WORKERS), "worker coverage")
    for name, entry in record["worker_outputs"].items():
        row = by_id[entry["receipt_id"]]
        require(Path(row["path"]).name == WORKERS[name] and Path(by_id[entry["worker_id"]]["path"]).name == name and
                digest(Path(row["location"]).read_bytes()) == entry["sha256"] == row["sha256"], name)
    erasure = record["erasure_replay"]
    require({erasure[k] for k in ("seed_id", "bridges_worker_id", "bridges_receipt_id", "audit_id",
                                   "historical_replay_id")}.issubset(seen), "erasure source coverage")
    paper = record["compression_paper"]
    pdf = by_id[paper["source_id"]]
    release = json.loads((root / "sources/google_cogentic_release.json").read_bytes())
    upstream = next(p for p in release["papers"] if p["id"] == "vc_sample_compression")
    require(paper["source_id"] == upstream["pdf_source"] and paper["sha256"] == pdf["sha256"] and
            len(pdf["reviewed_pages"]) == 1 and pdf["reviewed_pages"][0] == [1, pdf["page_count"]] == [1, 30]
            and pdf["review_status"] == "reviewed_in_full" and paper["byline_credit"] == upstream["credit"],
            "compression paper coverage")
    return record
