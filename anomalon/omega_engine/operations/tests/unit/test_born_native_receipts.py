"""Custody of the first exact Born checkpoint, including its surviving mutation."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[5]
DATA = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/born_native_001"
SOURCE = "a477befecafdd9b3588f3573342f9e651439420c"
TREE = "67ea76c5f72e001471ebaaaeedf4656cfdb391cf"


def read(path):
    return json.loads((DATA / path).read_bytes())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def test_born_capsule_preserves_every_indexed_byte_and_exact_source():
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
    cases = ["native", "python"] + ["mutations/" + c for c in [*read("mutations/journal.json")["cases"], "restored"]]
    for case in cases:
        receipt = read(case + "/receipt.json")
        assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
        assert receipt["authority_effect"] == "None"
        if case != "python":
            driver = "driver.py" if case == "native" else "mutation_driver.py"
            assert receipt["runner_sha256"] == sha((DATA / driver).read_bytes())
        for command in receipt["commands"]:
            assert command["failure"] is None
            for stream in ("stdout", "stderr"):
                assert sha((DATA / case / (command["name"] + "." + stream + ".log")).read_bytes()) == command[stream + "_sha256"]


def test_born_native_checkpoint_keeps_the_real_unregistered_declaration_failure():
    receipt = read("native/receipt.json")
    assert receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
    assert receipt["tracked_dirty"] is False and receipt["source_unchanged_after"] is True
    assert sum(p["executed"] for p in receipt["populations"]) == 224
    assert sum(p["passed"] for p in receipt["populations"]) == 223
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


def test_born_python_checkpoint_counts_eleven_executed_nonvacuous_cases():
    receipt = read("python/receipt.json")
    cases = list(ET.parse(DATA / "python/pytest.junit.xml").iter("testcase"))
    assert receipt["status"] == "PASS" and receipt["tracked_dirty"] is False
    assert receipt["pytest"]["workers"] == 8 and receipt["pytest"]["import_mode"] == "importlib"
    assert receipt["pytest"]["counts"]["executed"] == len(cases) == 11
    assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)


def test_six_killed_bypasses_one_survivor_and_byte_identical_restoration():
    journal = read("mutations/journal.json")
    assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED_WITH_ONE_SURVIVOR"
    assert journal["killed"] == ["empty-weights", "zero-denominator", "negative-weight", "zero-total", "normalization", "imaginary-component"]
    assert journal["survived"] == ["empty-amplitudes"]
    assert set(journal["cases"]) == set(journal["killed"] + journal["survived"])
    restored = read("mutations/restored/receipt.json")
    assert restored["status"] == "BYTE_IDENTICAL_RESTORATION_PASSED" and restored["tracked_dirty"] is False
    assert restored["populations"][0]["executed"] == restored["populations"][0]["passed"] == 187
    assert restored["populations"][0]["failed"] == 0
    for case in journal["cases"]:
        receipt = read("mutations/" + case + "/receipt.json")
        mutation = receipt["mutation"]
        raw = subprocess.check_output(["git", "cat-file", "blob", SOURCE + ":" + mutation["path"]], cwd=ROOT)
        assert raw.count(mutation["anchor"].encode()) == 1
        changed = raw.replace(mutation["anchor"].encode(), mutation["applied"].encode())
        assert raw != changed and sha(changed) == mutation["applied_sha256"]
        assert sha(raw) == mutation["original_sha256"] == restored["restoration_sha256"][mutation["path"]]
        stdout = (DATA / "mutations" / case / "native-witness.stdout.log").read_text(encoding="utf-8")
        stderr = (DATA / "mutations" / case / "native-witness.stderr.log").read_text(encoding="utf-8")
        command = next(c for c in receipt["commands"] if c["name"] == "native-witness")
        assert "could not compile" not in stderr and "The system cannot find" not in stdout
        if case in journal["killed"]:
            assert receipt["status"] == "EXPECTED_BYPASS_REJECTED" and command["exit_code"] == 101
            population = receipt["populations"][0]
            assert population["failed"] == population["executed"] == 1
            assert population["failing_tests"] == [mutation["test"]]
            assert "test " + mutation["test"] + " ... FAILED" in stdout
        else:
            assert receipt["status"] == "FAILED" and receipt["error"] == "EXPECTED_BYPASS_NOT_REJECTED"
            assert receipt["populations"] == [] and command["exit_code"] == 0
            assert "test " + mutation["test"] + " ... ok" in stdout
            assert "test result: ok. 1 passed; 0 failed;" in stdout
