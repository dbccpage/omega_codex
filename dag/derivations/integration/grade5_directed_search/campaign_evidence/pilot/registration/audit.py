"""Verify the scoped 05-C pilot records offline. Private replay opens SQLite read-only."""
import argparse
from contextlib import closing
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PILOT = HERE.parent
sys.path.insert(0, str(PILOT))
import live
import pilot

def require(value, text):
    if not value:
        raise ValueError(text)

def native_sources(path):
    checks = {
        "pfp_family": ["class ReaderV1", "class PromptNodeV1", "self.reader_digest",
                       "class CallRecordV1", "cost_microusd: int", "class FitnessV1"],
        "pfp_executor": ["class PfpTurnExecutor", "OPERATION_BINDING_MISMATCH",
                         "operad-pfp-shape-v1", "schema_valid"],
        "pfp_canon": ['id: "registered_operand"', '"op_lean4_constructive_kernel_axiom_audit"'],
        "pfp_antibody": ["def assess_antibody(", "def admit_antibody_by_operator("],
    }
    graph = json.loads((PILOT.parent.parent / "jobs.json").read_text())
    for key, markers in checks.items():
        source = graph["sources"][key]
        rev, name = source["url"].split("/blob/", 1)[1].split("/", 1)
        actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", f"{rev}:{name}"], text=True).strip()
        require(actual == source["git_blob"], f"{key} blob mismatch")
        content = subprocess.check_output(["git", "-C", str(path), "cat-file", "blob", actual], text=True)
        require(all(mark in content for mark in markers), f"{key} mapping changed")

def private_record(db, case, guarded):
    stage, contract, wire = live.request(db, case, guarded)
    row = live.known_attempt(db, stage, contract, wire)
    require(row is not None and row["state"] == "PILOT_ACQUIRED", "incomplete acquisition")
    saved = db.execute("SELECT raw FROM coverage_pilot_loads WHERE attempt=?", (row["n"],)).fetchone()
    require(saved is not None, "missing provider input items")
    result = live.score_one(row, case, guarded, saved[0])
    result.pop("provider_id")
    return {**result, "request_sha256": row["prompt_sha"], "micro_usd": row["charge"]}

def audit(pfp=None, journal=None):
    scores = json.loads((HERE / "trial.json").read_text())
    require(len(scores) == len(live.ARMS) == 4, "expected four arms")
    for result, (case, guarded) in zip(scores, live.ARMS):
        rows = pilot.case_rows(case)
        text = (pilot.prompt(rows, guarded) + "\n").encode()
        expected = hashlib.sha256(text).hexdigest()
        arm = "guard" if guarded else "baseline"
        require(result["stage"] == f"pilot-{case}-{arm}" and result["guard"] is guarded, "arm mismatch")
        require(result["case_sha256"] == pilot.binding(rows), "case mismatch")
        require(result["input_sha256"] == result["reported_input_sha256"] == expected and
                result["provider_input_verified"] is True, "unconfirmed prompt")
        require(result["actual_model"] == result["model"] == "gpt-6.2-sol" and
                result["reported_effort"] == result["effort"] == "xhigh", "reader mismatch")
        require(result["verdict"] == "FINITE_CHECKED", "a trial verdict changed")
        for field in ("request_sha256", "response_sha256", "answer_sha256", "input_items_sha256"):
            require(re.fullmatch("[0-9a-f]{64}", result[field]), f"invalid {field}")
    require(sum(x["micro_usd"] for x in scores) == 32974, "unexpected historical four-call valuation")
    tests = ["test_pilot.CoveragePilot." + name for name in (
        "test_three_independently_labelled_certificates", "test_nine_false_or_misbound_certificates",
        "test_format_and_type_mutations", "test_reduction_preserves_the_precise_failure",
        "test_held_out_panels_are_independent_cases", "test_arms_differ_only_by_guard")]
    subprocess.run([sys.executable, "-m", "unittest", *tests], cwd=PILOT, check=True)
    math_records = json.loads((PILOT.parent / "index.json").read_text())
    math = next(x for x in math_records if x["job"] == "05-C")
    owner = (PILOT.parent / math["artifact"]).read_bytes()
    require(math["receipt"]["evidence"] == "kernel-check" and math["receipt"]["exit_code"] == 0
            and hashlib.sha256(owner).hexdigest() == math["receipt"]["artifact_sha256"]
            and b"theorem accepted_index_transfers_license" in owner, "missing formal evidence")
    if pfp:
        native_sources(pfp)
    if journal:
        uri = journal.resolve(strict=True).as_uri() + "?mode=ro"
        with closing(sqlite3.connect(uri, uri=True)) as db:
            db.row_factory = sqlite3.Row
            actual = [private_record(db, case, guarded) for case, guarded in live.ARMS]
        require(actual == scores, "private replay disagrees with the scoped public trial record")
    print("Six scoped pilot outcomes verified."
          + (" Pinned native source mapping checked." if pfp else "")
          + (" Four private request, reply and input-item records replayed." if journal else ""))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pfp", type=Path, help="readable pinned PFP Git checkout")
    parser.add_argument("--native", action="store_true", help="check the pinned source checkout in PFP_REPO")
    parser.add_argument("--journal", type=Path, help="existing private live pilot journal")
    args = parser.parse_args()
    if args.native and not (args.pfp or os.getenv("PFP_REPO")):
        parser.error("--native requires --pfp or the PFP_REPO checkout path")
    audit(args.pfp or (Path(os.environ["PFP_REPO"]) if args.native else None), args.journal)
