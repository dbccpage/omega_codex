"""Finite norm diagnostics: retained bypass results and corrected witness mapping."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[5]
DATA = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/norms_native_001"
SOURCE = "b20957416ed54c4cdf2a16e6f6b319edc2440332"
TREE = "7c046027c73bc29487f90a7d1ce9c1ccb8bc9d43"


def read(path):
    return json.loads((DATA / path).read_bytes())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def test_norms_capsule_preserves_every_indexed_byte_and_exact_source():
    index = read("index.json")
    assert index["authority_effect"] == "None"
    assert index["source_commit"] == SOURCE and index["source_tree"] == TREE
    assert subprocess.check_output(["git", "rev-parse", SOURCE + "^{tree}"], cwd=ROOT).decode().strip() == TREE
    actual = sorted(p.relative_to(DATA).as_posix() for p in DATA.rglob("*") if p.is_file() and p != DATA / "index.json")
    assert [r["path"] for r in index["files"]] == actual and len(actual) == len(set(actual)) > 0
    for row in index["files"]:
        path = DATA / row["path"]
        assert path.resolve().is_relative_to(DATA)
        raw = path.read_bytes()
        assert len(raw) == row["bytes"] and sha(raw) == row["sha256"]
    journal = read("mutations/journal.json")
    cases = ["native", "python"] + ["mutations/" + c for c in [*journal["cases"], *journal["restorations"]]]
    for case in cases:
        receipt = read(case + "/receipt.json")
        assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
        assert receipt["authority_effect"] == "None"
        if case != "python":
            driver = "driver.py" if case == "native" else journal["driver_by_case"][case.split("/", 1)[1]]
            assert receipt["runner_sha256"] == sha((DATA / driver).read_bytes())
        for command in receipt["commands"]:
            assert command["failure"] is None
            for stream in ("stdout", "stderr"):
                assert sha((DATA / case / (command["name"] + "." + stream + ".log")).read_bytes()) == command[stream + "_sha256"]


def test_norms_native_checkpoint_keeps_the_real_unregistered_declaration_failure():
    receipt = read("native/receipt.json")
    assert receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
    assert receipt["tracked_dirty"] is False and receipt["source_unchanged_after"] is True
    assert sum(p["executed"] for p in receipt["populations"]) == 251
    assert sum(p["passed"] for p in receipt["populations"]) == 250
    assert [n for p in receipt["populations"] for n in p["failing_tests"]] == ["every_canonical_omega_functional_contract_is_registered"]
    for row in receipt["populations"]:
        stdout = (DATA / "native" / (row["name"] + ".stdout.log")).read_text(encoding="utf-8")
        matches = re.findall(r"test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out;", stdout)
        assert len(matches) == 1
        label, passed, failed, ignored, measured, filtered = matches[0]
        assert int(passed) == row["passed"] and int(failed) == row["failed"]
        assert int(ignored) == int(measured) == int(filtered) == 0
        assert "The system cannot find" not in stdout
        command = next(c for c in receipt["commands"] if c["name"] == row["name"])
        assert command["exit_code"] == (101 if label == "FAILED" else 0)
    assert next(c for c in receipt["commands"] if c["name"] == "all-target-clippy")["exit_code"] == 0


def test_norms_python_checkpoint_counts_seventy_executed_nonvacuous_cases():
    receipt = read("python/receipt.json")
    cases = list(ET.parse(DATA / "python/pytest.junit.xml").iter("testcase"))
    assert receipt["status"] == "PASS" and receipt["tracked_dirty"] is False
    assert receipt["pytest"]["workers"] == 8 and receipt["pytest"]["import_mode"] == "importlib"
    assert receipt["pytest"]["counts"]["executed"] == len(cases) == 70
    assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)


def test_norms_distinct_bypasses_keep_success_failure_and_restoration_separate():
    journal = read("mutations/journal.json")
    expected = ["order", "finite-input", "classification", "finite-result", "scaled-root", "absolute", "small-contribution", "zero-convention", "scale-floor", "zero-vector-path"]
    assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED_WITH_RESOLVED_WITNESS_GAP"
    assert journal["cases"] == expected
    assert journal["survived"] == ["zero-convention"]
    assert journal["killed"] == [c for c in expected if c != "zero-convention"]
    restored = [read("mutations/" + name + "/receipt.json") for name in journal["restorations"]]
    assert len(restored) == 2
    for receipt in restored:
        assert receipt["status"] == "BYTE_IDENTICAL_RESTORATION_PASSED" and receipt["tracked_dirty"] is False
        assert receipt["populations"][0]["executed"] == receipt["populations"][0]["passed"] == 203
        assert receipt["populations"][0]["failed"] == receipt["populations"][0]["ignored"] == 0
    for case in expected:
        receipt = read("mutations/" + case + "/receipt.json")
        mutation = receipt["mutation"]
        raw = subprocess.check_output(["git", "cat-file", "blob", SOURCE + ":" + mutation["path"]], cwd=ROOT)
        assert raw.count(mutation["anchor"].encode()) == 1
        changed = raw.replace(mutation["anchor"].encode(), mutation["applied"].encode())
        assert raw != changed and sha(changed) == mutation["applied_sha256"]
        assert sha(raw) == mutation["original_sha256"]
        assert all(r["restoration_sha256"][mutation["path"]] == sha(raw) for r in restored)
        stdout = (DATA / "mutations" / case / "native-witness.stdout.log").read_text(encoding="utf-8")
        stderr = (DATA / "mutations" / case / "native-witness.stderr.log").read_text(encoding="utf-8")
        command = next(c for c in receipt["commands"] if c["name"] == "native-witness")
        assert "could not compile" not in stderr and "The system cannot find" not in stdout
        if case == "zero-convention":
            assert receipt["status"] == "FAILED" and receipt["error"] == "EXPECTED_BYPASS_NOT_REJECTED"
            assert receipt["populations"] == [] and command["exit_code"] == 0
            assert "test result: ok. 1 passed; 0 failed;" in stdout
            continue
        assert receipt["status"] == "EXPECTED_BYPASS_REJECTED" and command["exit_code"] == 101
        population = receipt["populations"][0]
        assert population["failed"] == population["executed"] == 1
        assert population["ignored"] == 0 and population["filtered_out"] == 202
        assert population["failing_tests"] == [mutation["test"]]
        assert "test " + mutation["test"] + " ... FAILED" in stdout
        assert "panicked at" in stdout


def test_zero_vector_followup_changes_only_the_selected_witness_not_the_mutant():
    original = read("mutations/zero-convention/receipt.json")["mutation"]
    followup = read("mutations/zero-vector-path/receipt.json")["mutation"]
    assert original["test"] != followup["test"]
    for key in ("path", "anchor", "applied", "original_sha256", "applied_sha256"):
        assert original[key] == followup[key]
    raw = subprocess.check_output(["git", "cat-file", "blob", SOURCE + ":" + original["path"]], cwd=ROOT)
    for node in (original["test"], followup["test"]):
        assert re.search(rb"#\[test\]\s*fn " + node.rsplit("::", 1)[-1].encode() + rb"\(", raw)
    preflight = read("mutations/preflight_attempts.json")
    assert preflight["credited"] is False and len(preflight["attempts"]) == 2
    assert all(a["result"]["exit_code"] == 1 for a in preflight["attempts"])
