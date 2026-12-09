"""Retained quotient L1 and dependency-review tests, not whole-campaign authority."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[5]
DATA = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/l1_native_001"
SOURCE, TREE = "59be9dc9d2ff0fe6227b07a81f3d6d717e9a5f4d", "1ca311026162188a6e005553721361e445e99a0a"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads((DATA / path).read_bytes())


def test_l1_index_and_every_producer_output_bind_exact_source_bytes():
    index, journal = read("index.json"), read("mutations/journal.json")
    assert index["source_commit"] == SOURCE and index["source_tree"] == TREE and index["authority_effect"] == "None"
    assert subprocess.check_output(["git", "rev-parse", SOURCE + "^{tree}"], cwd=ROOT).decode().strip() == TREE
    actual = sorted(p.relative_to(DATA).as_posix() for p in DATA.rglob("*") if p.is_file() and p.name != "index.json")
    assert actual == [r["path"] for r in index["files"]] and len(actual) == len(set(actual)) > 0
    for row in index["files"]:
        target = DATA / row["path"]
        assert target.resolve().is_relative_to(DATA)
        raw = target.read_bytes()
        assert sha(raw) == row["sha256"] and len(raw) == row["bytes"]
    cases = {"native": "driver.py", "python": None, "binding": "binding_driver.py"}
    for group, details in journal["groups"].items():
        for case in [*details["cases"], "restored"]:
            cases["mutations/" + group + "/" + case] = details["driver"]
    for case, driver in cases.items():
        receipt = read(case + "/receipt.json")
        assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE and receipt["authority_effect"] == "None"
        if driver:
            assert receipt["runner_sha256"] == sha((DATA / driver).read_bytes())
        for command in receipt["commands"]:
            assert command["failure"] is None
            for stream in ("stdout", "stderr"):
                raw = (DATA / case / (command["name"] + "." + stream + ".log")).read_bytes()
                assert sha(raw) == command[stream + "_sha256"]


def test_l1_population_keeps_the_six_declaration_registry_failure_visible():
    receipt = read("native/receipt.json")
    assert receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
    assert receipt["tracked_dirty"] is False and receipt["source_unchanged_after"] is True
    functional = [p for p in receipt["populations"] if p["package"] == "omega_functional"]
    assert sum(p["executed"] for p in functional) == 262
    assert sum(p["passed"] for p in functional) == 261
    assert [n for p in functional for n in p["failing_tests"]] == ["every_canonical_omega_functional_contract_is_registered"]
    assert sum(p["executed"] for p in receipt["populations"]) == 275
    for row in receipt["populations"]:
        stdout = (DATA / "native" / (row["name"] + ".stdout.log")).read_text(encoding="utf-8")
        summaries = re.findall(r"test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out;", stdout)
        assert len(summaries) == 1
        label, passed, failed, ignored, measured, filtered = summaries[0]
        assert int(passed) == row["passed"] and int(failed) == row["failed"]
        assert int(ignored) == int(measured) == int(filtered) == 0
        assert next(c for c in receipt["commands"] if c["name"] == row["name"])["exit_code"] == (101 if label == "FAILED" else 0)
    for name in ("all-target-clippy", "core-all-target-clippy"):
        assert next(c for c in receipt["commands"] if c["name"] == name)["exit_code"] == 0


def test_l1_python_checkpoint_executed_eighty_five_cases_without_skips():
    receipt = read("python/receipt.json")
    cases = list(ET.parse(DATA / "python/pytest.junit.xml").iter("testcase"))
    assert receipt["status"] == "PASS" and receipt["tracked_dirty"] is False
    assert receipt["pytest"]["workers"] == 8 and receipt["pytest"]["import_mode"] == "importlib"
    assert receipt["pytest"]["counts"]["executed"] == len(cases) == 85
    assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)


def test_nine_l1_dependency_bypasses_fail_completed_tests_and_restore_identically():
    journal = read("mutations/journal.json")
    assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
    assert journal["applicable_attempts"] == journal["killed"] == 9 and journal["survived"] == []
    assert {k: v["restored_population"] for k, v in journal["groups"].items()} == {"python": 78, "native": 213, "core": 13}
    assert sum(len(v["cases"]) for v in journal["groups"].values()) == 9
    for group, details in journal["groups"].items():
        restored = read("mutations/" + group + "/restored/receipt.json")
        assert restored["tracked_dirty"] is False and restored["status"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
        assert restored["populations"][0]["executed"] == restored["populations"][0]["passed"] == details["restored_population"]
        for case in details["cases"]:
            prefix = "mutations/" + group + "/" + case
            receipt = read(prefix + "/receipt.json")
            m = receipt["mutation"]
            original = subprocess.check_output(["git", "cat-file", "blob", SOURCE + ":" + m["path"]], cwd=ROOT)
            assert original.count(m["anchor"].encode()) == 1
            changed = original.replace(m["anchor"].encode(), m["applied"].encode())
            assert changed != original and sha(changed) == m["applied_sha256"]
            assert sha(original) == m["original_sha256"] == restored["restoration_sha256"][m["path"]]
            assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
            population = receipt["populations"][0]
            assert population["failed"] == population["executed"] == 1
            expected = m["expected_failure"] if group == "python" else m["test"]
            assert population["failing_tests"] == [expected]
            witness = "python-witness" if group == "python" else "native-witness"
            command = next(c for c in receipt["commands"] if c["name"] == witness)
            assert command["exit_code"] == (1 if group == "python" else 101)
            if group == "python":
                cases = list(ET.parse(DATA / prefix / "pytest.junit.xml").iter("testcase"))
                assert len(cases) == 1 and cases[0].find("failure") is not None
                assert cases[0].find("error") is None and cases[0].find("skipped") is None
            else:
                stderr = (DATA / prefix / "native-witness.stderr.log").read_text(encoding="utf-8")
                stdout = (DATA / prefix / "native-witness.stdout.log").read_text(encoding="utf-8")
                assert "could not compile" not in stderr
                assert "test " + expected + " ... FAILED" in stdout
                assert population["ignored"] == 0 and population["filtered_out"] == details["restored_population"] - 1


def test_full_input_rust_audit_counts_git_sources_without_promoting_static_coverage():
    inventory = read("binding/audit/inventory.json")
    receipt = read("binding/audit/receipt.json")
    outcome = read("binding/audit/native.stdout.log")
    outer = read("binding/receipt.json")
    assert inventory["source_commit"] == SOURCE and inventory["source_tree"] == TREE
    tracked = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", "-z", SOURCE], cwd=ROOT).split(b"\0")
    rust = sorted(p.decode() for p in tracked if p.endswith(b".rs"))
    assert rust == sorted(s["path"] for s in inventory["sources"])
    assert len(rust) == outcome["audit"]["supplied_sources"] == 1419
    assert len(inventory["reviewed_bindings"]) == outcome["audit"]["supplied_bindings"] == 24
    assert receipt["status"] == "STATIC_INCOMPLETE" and receipt["finding_counts"]["UNBOUND_SOURCE"] == 1395
    assert outcome["static_bindings_complete"] is False and outcome["audit"]["behavioral_validation"] == "NOT_PERFORMED"
    owned = {r[k] for r in outcome["audit"]["checked_bindings"] for k in ("document", "source")}
    assert not [f for f in outcome["audit"]["findings"] if f["path"] in owned]
    assert outer["binary"] == receipt["native_binary"] and outer["source_unchanged_after"] is True
    for stream in ("stdout", "stderr"):
        assert sha((DATA / "binding/audit" / ("native." + stream + ".log")).read_bytes()) == receipt[stream + "_sha256"]
    excluded = read("index.json")["excluded_inputs"]
    assert len(excluded) == 1 and excluded[0]["path"] == "binding/audit/native.stdin.json"
    assert excluded[0]["sha256"] == inventory["input_sha256"] == receipt["input_sha256"] == outcome["input_sha256"]
    assert excluded[0]["bytes"] == inventory["input_bytes"] and not (DATA / excluded[0]["path"]).exists()
