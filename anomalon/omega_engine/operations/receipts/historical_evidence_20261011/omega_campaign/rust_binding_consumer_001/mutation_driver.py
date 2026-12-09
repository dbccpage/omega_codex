"""Isolated Python production-anchor bypass evidence. AuthorityEffect: None."""
import argparse
import json
import os
from pathlib import Path
import sys
import xml.etree.ElementTree as ET
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import (
    Recorder, PreflightError, digest, git, utc_now,
)

PATH = "omega_engine_operations/use_cases/verification/omega_rust_binding_audit.py"
TEST = "omega_engine_operations/tests/unit/test_omega_rust_binding_audit.py"
CASES = {
    "drop-external": [TEST + "::test_complete_population_is_not_inferred_from_reviewed_rows"],
    "drop-obligations": [TEST + "::test_unexecuted_obligations_cannot_disappear_or_be_promoted[remove-NATIVE_EXECUTION_OBLIGATION_POPULATION_MISMATCH]"],
    "restored": [
        TEST + "::test_complete_population_is_not_inferred_from_reviewed_rows",
        TEST + "::test_unexecuted_obligations_cannot_disappear_or_be_promoted[remove-NATIVE_EXECUTION_OBLIGATION_POPULATION_MISMATCH]",
    ],
}
ORIGINAL = "53de3596f7de634464a972bf30728dae6b58127945dbdc728fc862faea3000fc"
parser = argparse.ArgumentParser()
parser.add_argument("--name", choices=CASES, required=True)
parser.add_argument("--output", type=Path, required=True)
parser.add_argument("--expected-sha", required=True)
args = parser.parse_args()
root = Path.cwd()
output = args.output.resolve()
if output.exists() or output.is_relative_to(root.resolve()):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
source = (root / PATH).read_bytes()
if digest(source) != args.expected_sha:
    raise PreflightError("EXACT_PRODUCTION_ANCHOR_REQUIRED")
if args.name == "restored" and (digest(source) != ORIGINAL or git(root, "status", "--porcelain=v1")):
    raise PreflightError("BYTE_IDENTICAL_CLEAN_RESTORATION_REQUIRED")
output.mkdir(parents=True)
recorder = Recorder(output, dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
argv = [sys.executable, "-B", "-m", "pytest", "-q", "-p", "no:cacheprovider",
        "-n", "8", "--import-mode=importlib", "--basetemp", str(output / "temp"),
        "--junitxml", str(output / "pytest.junit.xml"), *CASES[args.name]]
try:
    recorder.run("pytest", argv, root)
except PreflightError:
    if recorder.records[-1]["exit_code"] != 1 or args.name == "restored":
        raise
junit = ET.parse(output / "pytest.junit.xml").getroot()
cases = list(junit.iter("testcase"))
failed = [case for case in cases if case.find("failure") is not None]
errors = [case for case in cases if case.find("error") is not None]
skipped = [case for case in cases if case.find("skipped") is not None]
expected_failed = 0 if args.name == "restored" else len(CASES[args.name])
if len(cases) != len(CASES[args.name]) or len(failed) != expected_failed or errors or skipped:
    raise PreflightError("EXPECTED_ASSERTION_RESULT_REQUIRED")
for case in failed:
    if ("AssertionError" not in case.find("failure").text
            and "DID NOT RAISE" not in case.find("failure").text):
        raise PreflightError("INTENDED_ASSERTION_MECHANISM_REQUIRED")
receipt = {
    "schema_version": "omega.binding-consumer.isolated-mutation.v1",
    "authority_effect": "None", "name": args.name,
    "source_commit": git(root, "rev-parse", "HEAD").decode().strip(),
    "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
    "production_path": PATH, "original_sha256": ORIGINAL, "observed_sha256": digest(source),
    "source_unchanged_during_test": (root / PATH).read_bytes() == source,
    "commands": recorder.records, "tests": CASES[args.name],
    "collected": len(cases), "executed": len(cases), "failed": len(failed),
    "failing_tests": [{"class": case.attrib["classname"], "name": case.attrib["name"]} for case in failed],
    "junit_sha256": digest((output / "pytest.junit.xml").read_bytes()),
    "status": "RESTORED_PASS" if args.name == "restored" else "INTENDED_ASSERTION_FAILED",
    "finished_utc": utc_now(),
}
if not receipt["source_unchanged_during_test"]:
    raise PreflightError("SOURCE_CHANGED_DURING_TEST")
(output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"status": receipt["status"], "executed": len(cases), "failed": len(failed)}))
