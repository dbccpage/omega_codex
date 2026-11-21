"""Recompute every recoverable claim of the recovered Authorization-Incompleteness corpus.

Run from the repository root:  python -I -X utf8 atlas/archive/papers/foundations/authorization_incompleteness/evidence/tools/recompute.py
It writes evidence/replay_results/recompute_report.json and prints a one-line verdict per check.

Nothing here executes the recovered PowerShell. The checks are:
  1. SHA-256 of every recovered file listed in formal_binding_manifest.md and in packet_manifest.json;
  2. the Rust port of the replay packet (verified, terminal open, countertraces, control-only inadequate);
  3. the Rust port of the carrier-candidate validator (non-strict: lists unrecovered evidence).
  Checks 2 and 3 run the binary auth_incompleteness_replay of code/rust/src/auth_incompleteness;
  4. the ported Lean axiom report (evidence/axiom_reports/ported_axioms.json) against the axiom ceilings
     recorded in the source README / manifest.

AuthorityEffect: None
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parents[5]
EVIDENCE = REPO / "atlas/archive/papers/foundations/authorization_incompleteness/evidence"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def hash_checks() -> list[dict]:
    text = (EVIDENCE / "original/formal_binding_manifest.md").read_text(encoding="utf-8")
    rows = []
    for m in re.finditer(r"\| `([^`]+)` \| `([0-9a-f]{64})` \|", text):
        rel, recorded = m.groups()
        local = EVIDENCE / ("reconstructed/lean-toolchain" if rel == "lean4/genx/lean-toolchain" else "original/" + rel)
        if not local.is_file():
            rows.append({"object": rel, "recorded": recorded, "status": "not_recovered"})
        else:
            actual = sha(local)
            rows.append({"object": rel, "recorded": recorded, "actual": actual, "status": ("match_reconstructed" if "reconstructed" in str(local) else "match") if actual == recorded else "MISMATCH"})
    return rows


CEILING_NONE = {
    "blank_symbol_is_not_option_absence", "write_and_halt_transition_writes_mark",
    "write_and_halt_transition_reaches_declared_halt", "decodeTapeSymbol_encodeTapeSymbol", "decodeMove_encodeMove",
    "closed_two_sided_terminalization_is_acceptance_complete",
}
PROPEXT_MODULES = ("DirectTuringMachineModels", "DirectTuringMachineTokenCodeModels", "TerminalAuthorizationBoundary")


def axiom_checks() -> dict:
    data = json.loads((EVIDENCE / "axiom_reports/ported_axioms.json").read_text(encoding="utf-8"))
    bad = []
    for entry in data["entries"]:
        name = entry["declaration"]
        short = name.rsplit(".", 1)[-1]
        in_propext_module = any(f".{m}." in name for m in PROPEXT_MODULES)
        expected = "propext" if (in_propext_module and short not in CEILING_NONE) else "none"
        if entry["axioms"] != expected:
            bad.append({"declaration": name, "got": entry["axioms"], "recorded_ceiling": expected})
    return {"declarations": data["count"], "deviations_from_recorded_ceilings": bad}


def rust_replay() -> dict:
    """Run the Rust replay binary; it prints one JSON report (packet and carrier candidates)."""
    command = ["cargo", "run", "-q", "--release", "-p", "tfqm_auth_incompleteness", "--", "--root", str(REPO)]
    result = subprocess.run(command, cwd=REPO / "code/rust", capture_output=True, text=True, check=False)
    if not result.stdout.strip():
        raise SystemExit("auth_incompleteness_replay printed nothing: " + result.stderr[-2000:])
    return json.loads(result.stdout)


def main() -> int:
    report: dict = {"produced": "2026-11-13", "hash_checks": hash_checks()}
    replay = rust_replay()
    packet = replay["packet"]
    report["packet_replay"] = {
        "status": packet["verification_status"],
        "terminal": packet["terminal"],
        "control_only_authorization": packet["evaluation"]["control_only_authorization"],
        "marked_countertraces": [c["source"] for c in packet["evaluation"]["marked_countertraces"]],
        "control_only_counterexample": packet["evaluation"]["control_only_counterexample"],
    }
    report["carrier_candidates"] = replay["carrier_candidates"]
    report["axioms"] = axiom_checks()
    out = EVIDENCE / "replay_results"
    out.mkdir(exist_ok=True)
    (out / "recompute_report.json").write_text(json.dumps(report, indent=1) + "\n", encoding="utf-8", newline="\n")
    h = report["hash_checks"]
    print("hashes: match", sum(r["status"].startswith("match") for r in h), "mismatch", sum(r["status"] == "MISMATCH" for r in h),
          "not_recovered", sum(r["status"] == "not_recovered" for r in h))
    print("packet:", report["packet_replay"]["status"], report["packet_replay"]["terminal"])
    candidates = report["carrier_candidates"]
    print("candidates:", len(candidates.get("candidates", [])), "unresolved evidence",
          len(candidates.get("unresolved_evidence", [])), candidates.get("refused", ""))
    print("axioms: declarations", report["axioms"]["declarations"], "deviations", len(report["axioms"]["deviations_from_recorded_ceilings"]))
    ok = (not any(r["status"] == "MISMATCH" for r in h) and packet["verification_status"] == "verified"
          and "refused" not in candidates and not report["axioms"]["deviations_from_recorded_ceilings"])
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
