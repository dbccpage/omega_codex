"""Resolve the five archival claims against the files in their pinned trees."""
import argparse
import ast
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess
from types import SimpleNamespace
from typing import List


PFP = "8050c66900899771766f33e8f5fdd200b7dd9120"
SHELF = "papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check(repo, root):
    def read(path):
        return subprocess.check_output(["git", "-C", str(repo), "show", f"{PFP}:{path}"])

    recovered = json.loads(read(SHELF + "docs/history_recovery/recovered_sources/results/genesis_receipt.json"))
    findings = read("workflows/tasks/certified_challenges/findings/symbol_game_challenge_and_demos_findings.md")
    cited = sorted(set(re.findall(rb"REC_GENESIS_SUITE_\d+", findings)))
    require(cited == [b"REC_GENESIS_SUITE_1790611114"] and recovered["receipt_id"] ==
            "REC_GENESIS_SUITE_1790618314", "Genesis receipt or findings citation changed")
    yield "OWE-6037", {"recovered": recovered["receipt_id"], "cited": cited[0].decode()}

    path = SHELF + "docs/fixture_replay_2026_10_03_meron_offline_mock/"
    receipt = json.loads(read(path + "demo_meron_2d_benchmark/receipt.json"))
    result = receipt["result"]
    raw_digests = {name: hashlib.sha256(read(path + "demo_meron_2d_benchmark/" + name)).hexdigest()
                   for name in receipt["artifacts_sha256"]}
    mismatches = {name: {"git_blob_sha256": value, "listed_sha256": receipt["artifacts_sha256"][name]}
                  for name, value in raw_digests.items() if receipt["artifacts_sha256"][name] != value}
    m = result["metrics_summary"]
    counts = [m[key] for key in ("total_evaluations", "valid_wire_count", "opcode_hit_count", "exact_match_count")]
    runs = sorted((model["avg_latency_ms"], model["total_turns"]) for model in result["model_summaries"].values())
    require(counts == [24]*4 and runs == [(120,8),(350,8),(850,8)], "mock benchmark counts")
    scope = json.loads(read(path + "summary.json"))
    require(scope["provider"] == "offline_mock" and "generate_mock_model_response" in scope["note"] and
            b"returns the expected wire" in read(SHELF + "paper.md") and result["scoring"] == "offline_mock"
            and result["live"] is False and result["live_turn_proposer_called"] is False, "mock provenance")
    yield "OWE-6060", {"counts": counts, "latency_ms_and_turns": runs, "live": result["live"], "raw_digest_mismatches": mismatches}

    probes = root / "atlas/archive/004_cognitive_warfare_and_limits_of_knowing/180_research/2026_10_23_rsi_review/supplied_packet/review_probes.json"
    entry = json.loads(probes.read_bytes())["findings"]["equal_reports_receive_prescribed_stale_defect"]
    require(entry == {"confirmed": True, "delivered_reports": [0,0], "emitted_reports": [0,0],
                      "prescribed_phi1": "1/6"}, "stale-report probe")
    yield "OWE-6080", entry

    # Execute just the three tracker class definitions from the reviewed revision.
    # The model input supplies the same three rational fields as the upstream triad.
    path = "pfp/domain/ddc/dda.py"
    classes = [n for n in ast.parse(read(path)).body if isinstance(n, ast.ClassDef) and
               n.name in {"DDALetter", "DDATraceNode", "LyapunovTracker"}]
    require(len(classes) == 3, "missing tracker classes")
    env = dict(dataclass=dataclass, Enum=Enum, List=List, Fraction=Fraction, hashlib=hashlib, DefectTriad=SimpleNamespace)
    exec(compile(ast.Module(classes, type_ignores=[]), path, "exec"), env)
    tracker = env["LyapunovTracker"]()
    letters = env["DDALetter"]
    def record(letter, phi, gamma):
        tracker.record_step(letter, SimpleNamespace(phi_1=Fraction(phi), gamma_2=Fraction(gamma), xi=0), "")
    record(letters.R, 0, 0)
    record(letters.E, 0, 1)
    record(letters.M, 0, 1)
    record(letters.LAMBDA, 1, 1)
    require(tracker.is_strictly_monotonic(), "tracker no longer accepts these steps")
    for letter in (letters.E, letters.M):
        try:
            record(letter, 2, 1)
        except ValueError:
            continue
        raise ValueError("positive Phi move passed")
    yield "OWE-6091", {"accepted_energy": [int(n.phi_1+n.gamma_2) for n in tracker.nodes],
                       "accepted_steps": [n.letter.value for n in tracker.nodes], "positive_phi_refused": ["E","M"]}

    packet = "workflows/tasks/certified_challenges/c056_dfa_minimization_equivalence/"
    require("k ≤ 10" in read(packet + "CHALLENGE.md").decode(), "missing promised upper parameter")
    case_dir = packet + "judge_packet/cases"
    paths = subprocess.check_output(["git","-C",str(repo),"ls-tree","-r","--name-only",PFP,"--",case_dir],
                                    text=True).splitlines()
    cases = [json.loads(read(p)) for p in paths if p.endswith(".json")]
    found = {}
    for case in cases:
        expression = case.get("regex")
        if case.get("task") == "MINIMIZE" and isinstance(expression, str):
            match = re.fullmatch(r"\(a\|b\)\*a((?:\(a\|b\))*)", expression)
            if match:
                found[case["case_id"]] = 1 + match[1].count("(a|b)")
    require(len(cases) == 64 and sorted(found.values()) == [2,3], "named suffix-family MINIMIZE cases")
    yield "OWE-6377", {"hidden_cases":len(cases), "explicit_family":found, "spec_max_k":10}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pfp", type=Path)
    args = parser.parse_args()
    print(json.dumps(dict(check(args.pfp, Path(__file__).resolve().parents[4])), indent=2))
