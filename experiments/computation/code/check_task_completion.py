"""Check finite task-completion evidence. Pass --replay for Lean, Rust and the three archived workers."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

from check_lean_package import ROOT, lean, require
from check_stack_projection import rust_controls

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


def digest(data):
    return hashlib.sha256(data).hexdigest()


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


def replay(root, sources, record):
    graph = json.loads((root / "computation_dag.json").read_bytes())
    replay_erasure(root, graph, sources, record)
    host = root.parents[1]
    by_id = {r["id"]: r for r in sources}
    for exe, field in (("lean", "lean_version"), ("rustc", "rust_version")):
        require(subprocess.check_output([exe, "--version"], cwd=host, encoding="utf8").strip() == record[field], exe)
    queries = "\n".join("#print axioms " + n for n in record["theorem_axioms"])
    cache = Path(by_id[record["package_import"]["olean"]["source_id"]]["location"]).parents[1]
    output = lean((root / LEAN).read_text(encoding="utf8") + "\n" + queries, host, cache).splitlines()
    for name, axioms in record["theorem_axioms"].items():
        suffix = "depends on axioms: [" + ", ".join(axioms) + "]" if axioms else "does not depend on any axioms"
        require(f"'{name}' {suffix}" in output, name)
    rust_controls(RUST, TESTS)
    suite = json.loads(Path(by_id[record["suite_id"]]["location"]).read_bytes())["double_run_replay"]["modules"]
    for name, entry in record["worker_outputs"].items():
        worker = by_id[entry["worker_id"]]["location"]
        with tempfile.TemporaryDirectory() as temp:
            if name == "erasure_census.py":
                subprocess.run([sys.executable, "-IB", worker], cwd=temp, stdout=subprocess.DEVNULL, check=True)
                data = (Path(temp) / "experiments/computation/witnessed_difference_erasure/evidence/erasure_census.json").read_bytes()
            else:
                data = subprocess.check_output([sys.executable, "-IB", worker, "--stdout"], cwd=temp)
                require(digest(data) == suite[Path(name).stem]["sha256"], name)
        require(data == Path(by_id[entry["receipt_id"]]["location"]).read_bytes(), name)
        if name == "exact_qi_circuit_replay.py":
            ops = runpy.run_path(worker)
            require(ops["mat_vec"](ops["scalar_eye"](2), [(1, 0), (2, 0), (3, 0)]) == [(1, 0), (2, 0)], "shape control")
            require(ops["cyc_add"]((1, 2), (3,)) == (4,), "ring shape control")
            raw_gates = ops["compile_qft_gates"](1)
            require(raw_gates == [("H", 0)], "one-qubit circuit")
            one_qubit = ops["apply_qft_gate_left"](1, 1, raw_gates[0], [[(1,), (0,)], [(0,), (1,)]])
            require([one_qubit[k][1] for k in range(2)] == [(1,), (-1,)], "one-qubit odd-input amplitudes")
            cases = json.loads(data)["general_n_cyclotomic_qft"]["cases"]
            require([r["n"] for r in cases if r["shor_period2_comb_ok"]] == [1, 2, 3, 4], "archived flag")


def replay_erasure(root, graph, sources, record):
    by_id = {r["id"]: r for r in sources}
    def raw(sid):
        return Path(by_id[sid]["location"]).read_bytes()
    evidence = record["erasure_replay"]
    seed = raw(evidence["seed_id"]).decode("utf-8-sig")
    names = ["WitnessedDifferenceErasure." + n for n in re.findall(r"^theorem (\w+)", seed, re.M)]
    require(names == evidence["seed_declarations"], "seed names")
    output = lean(seed + "\n" + "\n".join("#print axioms " + n for n in names), root.parents[1]).splitlines()
    require(all(f"'{n}' does not depend on any axioms" in output for n in names), "seed dependencies")
    worker = by_id[evidence["bridges_worker_id"]]["location"]
    result = subprocess.check_output([sys.executable, "-IB", worker, "--stdout"])
    require(result == raw(evidence["bridges_receipt_id"]), "bridge output")
    audit = json.loads(raw(evidence["audit_id"]))
    def lf_bytes(path):
        return path.read_bytes().replace(b"\r\n", b"\n")
    external, archived = Path(audit["external_source_root"]), Path(graph["source_root"])
    archive_count = 0
    for file in audit["files"]:
        require(digest(lf_bytes(external / file["source_rel"])) == file["source_lf_sha256"], file["source_rel"])
        if file["archive_rel"]:
            require(digest(lf_bytes(archived / file["archive_rel"])) == file["archive_lf_sha256"], file["archive_rel"])
            archive_count += 1
    require((len(audit["files"]), archive_count) == (42, 38), "LF source reconciliation")
    def member(name):
        row = next(f for f in audit["files"] if Path(f["source_rel"]).name == name)
        return json.loads(lf_bytes(archived / row["archive_rel"]))
    transitions = member("transition_proposal.json")["transitions"]
    marks = set(member("transition_contract.json")["marked_cell_accepts"])
    require(len(transitions) == 4 and len({r["from"] for r in transitions}) == 4, "four distinct states")
    def tag_count(states, answer):
        groups = {}
        for t in states:
            groups.setdefault(t["outcome"], set()).add(answer(t))
        return max(map(len, groups.values()), default=0)
    reached = set()
    current = "runningBlank"
    while current not in reached:
        reached.add(current)
        current = next(t["to"] for t in transitions if t["from"] == current)
    require(reached == {"runningBlank", "haltedBlank"} and
            tag_count(transitions, lambda t: t["to"]) == 1 and
            tag_count(transitions, lambda t: t["from"] in marks) == 2 and
            tag_count([t for t in transitions if t["from"] in reached], lambda t: t["from"] in marks) == 1,
            "report-relative tasks")
    concrete = []
    for t in transitions:
        state = "TaskCompletion.Packet.State." + t["from"]
        concrete.extend([f"#guard TaskCompletion.Packet.outcome {state} == .{t['outcome']}",
                         f"#guard TaskCompletion.Packet.successor {state} == .{t['to']}",
                         f"#guard TaskCompletion.Packet.marked {state} == {str(t['from'] in marks).lower()}"])
    cache = Path(by_id[record["package_import"]["olean"]["source_id"]]["location"]).parents[1]
    lean((root / LEAN).read_text(encoding="utf8") + "\n" + "\n".join(concrete), root.parents[1], cache)
    historical = json.loads(raw(evidence["historical_replay_id"]))["packet"]
    require(member("terminal_policy.json")["on_verified"] == historical["terminal"] == "open"
            and historical["source_claimed_pass_used"] is False, "historical verification scope")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    record = validate(ROOT, graph, sources)
    if args.replay:
        replay(ROOT, sources, record)
    print(f"Task completion validated. Native replay {args.replay}.")
