"""Replay custody of two finite checkpoints without making their failures green."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[5]
DATA = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/functional_contract_recovery_001"
GROUPS = {
    "dependencies": ("36b362c8207070e3f02ddeecfd3cec5b5b3b5465", "4f8d8dae722d325ed99bfbe496173dc78b48c975", 68, ["pending-population", "source-digest"]),
    "certified-mass": ("1441bad82bd310965a33c1328c7e68b606db5c79", "5b14d37fc237b85045efbea9ff30465d7bb68d76", 67, ["schema", "carrier", "dual-value", "denominator"]),
}


def read(path):
    return json.loads((DATA / path).read_bytes())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def test_recovery_index_and_each_producer_output_are_exact_source_bound():
    index = read("index.json")
    actual = sorted(p.relative_to(DATA).as_posix() for p in DATA.rglob("*") if p.is_file() and p != DATA / "index.json")
    assert index["authority_effect"] == "None"
    assert [r["path"] for r in index["files"]] == actual
    assert len(actual) == len(set(actual)) > 0
    for row in index["files"]:
        path = DATA / row["path"]
        assert path.resolve().is_relative_to(DATA)
        assert len(path.read_bytes()) == row["bytes"] and sha(path.read_bytes()) == row["sha256"]
    for group, (source, tree, _, mutants) in GROUPS.items():
        assert index["sources"][group] == {"commit": source, "tree": tree}
        for case in ["checkpoint", "python", *["mutations/" + m for m in [*mutants, "restored"]]]:
            receipt = read(group + "/" + case + "/receipt.json")
            assert receipt["source_commit"] == source and receipt["source_tree"] == tree
            assert receipt["authority_effect"] == "None"
            if case != "python":
                driver = "checkpoint_driver.py" if case == "checkpoint" else "mutation_driver.py"
                assert receipt["runner_sha256"] == sha((DATA / group / driver).read_bytes())
            for command in receipt["commands"]:
                assert command["failure"] is None
                for stream in ("stdout", "stderr"):
                    raw = (DATA / group / case / (command["name"] + "." + stream + ".log")).read_bytes()
                    assert sha(raw) == command[stream + "_sha256"]


def test_native_populations_keep_actual_failed_gates_and_fixture_setup_failures():
    for group, total, failed in [("dependencies", 10, 1), ("certified-mass", 216, 14)]:
        receipt = read(group + "/checkpoint/receipt.json")
        assert receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
        assert receipt["tracked_dirty"] is False and receipt["source_unchanged_after"] is True
        assert sum(p["executed"] for p in receipt["populations"]) == total
        assert sum(p["failed"] for p in receipt["populations"]) == failed
        for row in receipt["populations"]:
            text = (DATA / group / "checkpoint" / (row["name"] + ".stdout.log")).read_text(encoding="utf-8")
            summaries = re.findall(r"test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out;", text)
            assert len(summaries) == 1
            label, passed, failures, ignored, measured, filtered = summaries[0]
            assert int(passed) == row["passed"] and int(failures) == row["failed"]
            assert int(ignored) == int(measured) == int(filtered) == 0
            command = next(c for c in receipt["commands"] if c["name"] == row["name"])
            assert command["exit_code"] == (101 if label == "FAILED" else 0)
    mass = read("certified-mass/checkpoint/receipt.json")
    assert next(p for p in mass["populations"] if p["name"] == "documentation")["kind"] == "compile-time documentation witness"
    assert next(c for c in mass["commands"] if c["name"] == "all-target-clippy")["exit_code"] == 101
    for target in ("functional_boundary", "conformance_gamma2_trichotomy"):
        text = (DATA / "certified-mass/checkpoint" / (target + ".stdout.log")).read_text(encoding="utf-8")
        assert "The system cannot find the path specified" in text


def test_clean_python_receipts_count_every_case_without_silent_skip_credit():
    for group, (_, _, count, _) in GROUPS.items():
        receipt = read(group + "/python/receipt.json")
        cases = list(ET.parse(DATA / group / "python/pytest.junit.xml").iter("testcase"))
        assert receipt["status"] == "PASS" and receipt["source_unchanged_after"] is True
        assert receipt["pytest"]["workers"] == 8 and receipt["pytest"]["import_mode"] == "importlib"
        assert receipt["pytest"]["counts"]["executed"] == len(cases) == count
        assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)


def test_six_bypasses_change_exact_anchors_and_restore_identical_source_bytes():
    for group, (source, _, _, mutants) in GROUPS.items():
        restored = read(group + "/mutations/restored/receipt.json")
        assert restored["status"] == read(group + "/mutations/journal.json")["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
        assert restored["tracked_dirty"] is False
        assert sum(p["executed"] for p in restored["populations"]) == (63 if group == "dependencies" else 180)
        assert all(p["failed"] == 0 for p in restored["populations"])
        for case in mutants:
            receipt = read(group + "/mutations/" + case + "/receipt.json")
            mutation = receipt["mutation"]
            raw = subprocess.check_output(["git", "cat-file", "blob", source + ":" + mutation["path"]], cwd=ROOT)
            assert raw.count(mutation["anchor"].encode()) == 1
            changed = raw.replace(mutation["anchor"].encode(), mutation["applied"].encode())
            assert raw != changed and sha(changed) == mutation["applied_sha256"]
            assert sha(raw) == mutation["original_sha256"] == restored["restoration_sha256"][mutation["path"]]
            assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
            expected = mutation.get("expected_failure", mutation.get("test"))
            population = receipt["populations"][0]
            assert population["failed"] == population["executed"] == 1 and population["failing_tests"] == [expected]
            if group == "dependencies":
                cases = list(ET.parse(DATA / group / "mutations" / case / "pytest.junit.xml").iter("testcase"))
                assert len(cases) == 1 and cases[0].find("failure") is not None
                assert cases[0].find("error") is None and cases[0].find("skipped") is None
            else:
                stdout = (DATA / group / "mutations" / case / "native-witness.stdout.log").read_text(encoding="utf-8")
                stderr = (DATA / group / "mutations" / case / "native-witness.stderr.log").read_text(encoding="utf-8")
                assert "test " + expected + " ... FAILED" in stdout
                assert "could not compile" not in stderr and "The system cannot find" not in stdout


def test_binding_audit_and_strict_completion_stay_incomplete():
    receipt = read("dependencies/checkpoint/binding-audit/receipt.json")
    inventory = read("dependencies/checkpoint/binding-audit/inventory.json")
    assert receipt["status"] == "STATIC_INCOMPLETE"
    assert inventory["counts"]["rust_sources"] == 1414 and inventory["counts"]["bindings"] == 11
    assert receipt["finding_counts"]["UNBOUND_SOURCE"] == 1403
    excluded = read("index.json")["excluded_inputs"]
    assert len(excluded) == 1 and excluded[0]["sha256"] == receipt["input_sha256"]
    completeness = (DATA / "dependencies/checkpoint/projection-completeness.stderr.log").read_text(encoding="utf-8")
    assert "PROJECTION_RECONCILIATION_INCOMPLETE: 258" in json.loads(completeness)["error"]
