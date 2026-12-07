"""Replay the residue-square failure DAG and its finite Woland report refinements."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from graphlib import TopologicalSorter
from itertools import combinations
from pathlib import Path

import check_residue_separation as fields

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
GRAPH = HERE / "residue_square_obstruction_dag.json"
MODULES = ("HigherPowerMajorant", "ResidueCocycle", "DiagonalBudget", "AggregateLiftBudget")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate_dag(dag, root):
    """Resolve each pinned source and line span before traversing use_before edges."""
    sources = {}
    rule = dag["comparison_rules"]
    for doc in dag["documents"]:
        path = (root / doc["path"]).resolve()
        require(path.is_relative_to(root) and doc["id"] not in sources, "invalid source")
        raw = path.read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(blob == doc["git_blob_sha"], f"source changed: {doc['path']}")
        sources[doc["id"]] = len(raw.splitlines())
        if doc["id"] == rule["document"]:
            lo, hi = rule["lines"]
            require(1 <= lo <= hi <= sources[doc["id"]], "invalid V1 rule span")
            span = b"".join(raw.splitlines(keepends=True)[lo - 1:hi])
            require(hashlib.sha256(span).hexdigest() == rule["span_sha256"],
                    "the historical V1 comparison rules changed")
    require(rule["document"] in sources, "missing V1 comparison source")
    ids = set()
    deps = {}
    for node in dag["nodes"]:
        key = node["id"]
        require(key not in ids and all(node[k] for k in (
            "id", "title", "status", "demand", "obstruction", "witness", "sources",
            "first_attempt", "preserve", "reopen_when")), f"incomplete or duplicate node: {key}")
        ids.add(key)
        deps[key] = set()
        terms = node["holds_on"]
        require(terms and len(terms) == len(set(terms)) and
                all(dag["terms"].get(t) for t in terms), f"unknown or duplicate terms: {key}")
        for source in node["sources"]:
            lo, hi = source["lines"]
            require(1 <= lo <= hi <= sources[source["document"]], f"invalid span: {key}")
    for edge in dag["edges"]:
        a, b = edge["from"], edge["to"]
        require(a in ids and b in ids and a not in deps[b] and edge["relation"] == "use_before",
                f"invalid dependency: {edge}")
        deps[b].add(a)
    order = list(TopologicalSorter(deps).static_order())
    statuses = {node["id"]: node["status"] for node in dag["nodes"]}
    for branch in ("real-lean", "distinct-primes", "structural-lift"):
        require(statuses.get(branch) == "open_obligation", f"unsupported closure: {branch}")
    require(dag["authority_effect"] == "None", "graph authority changed")
    return order


def choose_observations(rows, roster, retained, available):
    """Keep the observed report. Add the first available bit that separates a live conflict."""
    require(len(roster) == len(set(roster)) and roster and all(k in rows for k in roster),
            "invalid control roster")
    require(set(retained) <= set(available) <= {"at2", "at3"}, "unavailable observation")
    selected = list(retained)
    learned = []
    while True:
        conflicts = [(a, b) for a, b in combinations(roster, 2)
                     if rows[a]["demand"] != rows[b]["demand"] and
                     all(rows[a][k] == rows[b][k] for k in ["closure", *selected])]
        if not conflicts:
            return {"added": learned, "unresolved": []}
        new = next((k for k in available if k not in selected and
                    any(rows[a][k] != rows[b][k] for a, b in conflicts)), None)
        if new is None:
            return {"added": learned, "unresolved": [list(pair) for pair in conflicts]}
        learned.append(new)
        selected.append(new)


def trace_findings(rows):
    findings = []
    if [r["letter"] for r in rows[:4]] != list("CIRI"):
        findings.append("opening_basis_and_witness_sequence")
    for i, row in enumerate(rows):
        op = row["letter"]
        if op in {"I", "M", "T"} and row["before_state"] != row["after_state"]:
            findings.append(f"{row['seq']}:state_changed_on_{op}")
        if i and rows[i - 1]["letter"] == "M" and op not in {"C", "Λ", "T"}:
            findings.append(f"{row['seq']}:missing_restart")
        if op == "D" and not row.get("loss_ledger"):
            findings.append(f"{row['seq']}:missing_descent_ledger")
    return findings


def run(*args, cwd=HERE):
    return subprocess.run(args, cwd=cwd, check=True, stdout=subprocess.PIPE,
                          text=True).stdout


def lean_evidence(tmp):
    version = run("lean", "--version").strip()
    pin = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(f"version {pin}," in version, "Lean toolchain differs from package pin")
    census, observations, signature_runs = {}, {}, []
    for module in MODULES:
        source = (HERE / f"{module}.lean").read_text()
        namespace = re.search(r"^namespace (\S+)$", source, re.M)[1]
        names = [f"{namespace}.{name}" for name in re.findall(r"^theorem (\w+)", source, re.M)]
        probe = tmp / f"{module}.lean"
        probe.write_text(source + "\n" + "\n".join(f"#print axioms {n}" for n in names) + "\n")
        first = run("lean", "-DwarningAsError=true", str(probe))
        second = run("lean", "-DwarningAsError=true", str(probe))
        require(first == second, f"Lean outputs differ: {module}")
        reports = dict(re.findall(
            r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])$",
            first, re.M))
        for name in names:
            deps = re.search(r"\[(.*?)\]", reports[name])
            census[name] = sorted(deps[1].split(", ")) if deps else []
            require(set(census[name]) <= ALLOWED_AXIOMS, f"unexpected dependency: {name}")
        if module == "HigherPowerMajorant":
            signature_runs = [first, second]
        for line in first.splitlines():
            if line.startswith("WOLAND_OBS "):
                _, name, closure, at2, at3, demand = line.split()
                require(name not in observations, "duplicate Lean observation")
                observations[name] = dict(closure=closure, at2=at2, at3=at3, demand=demand)
    log = tmp / "higher-power.log"
    log.write_text("".join(signature_runs))
    fields.check(fields.NOTE, log)
    return version, census, observations


def verify_gate(receipt):
    work = json.loads((HERE / "residue_square_work.json").read_text())
    require(receipt["item_id"] == work["item_id"] and receipt["gate_verdict"] == "Pass" and
            receipt["gtoc_classification"] == "OpenObstruction" and
            receipt["authority_effect"] == "None" and receipt["promotion_allowed"] is False and
            receipt["render_allowed"] is False, "invalid gate scope")
    for kind, field in [("work", "work_packet_sha256"), ("proposal", "proposal_sha256")]:
        require(receipt[field] == hashlib.sha256((HERE / f"residue_square_{kind}.json").read_bytes()).hexdigest(),
                f"unbound {kind} receipt")
    defect, = receipt["per_defect"]
    require(defect["defect_id"] == "cross-term" and defect["letters"] == "R" and
            defect["classification"] == "Open" and defect["phi"] == defect["gamma"] == 1 and
            defect["final_residual"] == [True, False] and defect["operation_laws_verified"] is True
            and defect["violations"] == [], "gate did not replay the open binary projection")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gate-bin", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    dag = json.loads(GRAPH.read_text())
    order = validate_dag(dag, ROOT)
    with tempfile.TemporaryDirectory() as tmp:
        version, census, rows = lean_evidence(Path(tmp))
    trials = {}
    for case in dag["report_trials"]:
        require(case["id"] not in trials, "duplicate report trial")
        result = choose_observations(rows, case["roster"], case["retained"], case["available"])
        require(result == case["expected"], f"finite report replay failed: {case['id']}")
        trials[case["id"]] = result
    require(set(trials) == {"original", "retained", "extended"}, "missing roster regression")
    tape = [json.loads(line) for line in fields.TRACE.read_text().splitlines()]
    findings = trace_findings(tape)
    require(findings == dag["historical_tape_findings"], "historical V1 findings changed")
    cmd = ([str(args.gate_bin.resolve())] if args.gate_bin else
           ["cargo", "run", "--quiet", "--locked", "--offline", "--manifest-path",
            str(ROOT / "code/rust/Cargo.toml"), "-p", "engine_wdp", "--bin", "dda_gate", "--"])
    receipt = json.loads(run(*cmd, "verify", "--work-packet", "residue_square_work.json",
                             "--proposal", "residue_square_proposal.json"))
    verify_gate(receipt)
    inputs = [ROOT / doc["path"] for doc in dag["documents"]]
    inputs.extend([GRAPH, Path(__file__), HERE / "check_residue_separation.py",
                   HERE / "test_residue_dag.py", HERE / "lean-toolchain"])
    source_hashes = {f.relative_to(ROOT).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest()
                     for f in inputs}
    result = dict(lean=version, public_theorem_axioms=census, observations=rows,
                  report_trials=trials, historical_tape_findings=findings, rust=receipt,
                  source_snapshot=dag["source_snapshot"], source_sha256=source_hashes,
                  kernel_command="lean -DwarningAsError=true <source plus public axiom queries>",
                  runs_per_module=2, gate_command="dda_gate verify --work-packet residue_square_work.json --proposal residue_square_proposal.json",
                  replay="python3 replay_residue_dag.py", exit_code=0)
    if args.receipt:
        target = args.receipt.resolve()
        require(not target.is_relative_to(ROOT) or target == HERE / "residue_square_receipt.json",
                "use the designated receipt path or a path outside the checkout")
        target.write_text(json.dumps(result, ensure_ascii=False, sort_keys=True, indent=2) + "\n")
    else:
        stored = json.loads((HERE / "residue_square_receipt.json").read_text())
        # The platform in lean --version can differ across hosts using the same pin.
        require({k: v for k, v in stored.items() if k != "lean"} ==
                {k: v for k, v in result.items() if k != "lean"}, "deposited receipt is stale")
    print(f"DAG {len(order)} nodes, {len(dag['edges'])} edges; Lean {len(census)} public theorems")
    for key, trial in trials.items():
        print(f"{key}: {trial}")
    print("Binary projection only: Pass / OpenObstruction; phi=1 gamma=1; authority=None")
    print("Open: real-lean; distinct-primes; structural-lift")


if __name__ == "__main__":
    main()
