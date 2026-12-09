"""Exact-source custody of the Cargo boundary repair and prior Born cleanup."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[5]
DATA = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/cargo_boundary_001"
SOURCES = {
    "cleanup": ("3101042d666165894e52eca078833256428a84b9", "e06b929c812b3215deab0c5b7e21a862cbbdf456"),
    "boundary": ("7e104d0834badebc45d649119bf501bc78d70cb7", "cebe8fe19d901a49c5fd7835ce9cecc70a7d3362"),
}


def read(path):
    return json.loads((DATA / path).read_bytes())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def test_cargo_boundary_capsule_retains_every_indexed_byte_and_source_bound_producer():
    index = read("index.json")
    actual = sorted(p.relative_to(DATA).as_posix() for p in DATA.rglob("*") if p.is_file() and p != DATA / "index.json")
    assert index["authority_effect"] == "None"
    assert [r["path"] for r in index["files"]] == actual and len(actual) == len(set(actual)) > 0
    for row in index["files"]:
        path = DATA / row["path"]
        assert path.resolve().is_relative_to(DATA)
        raw = path.read_bytes()
        assert len(raw) == row["bytes"] and sha(raw) == row["sha256"]
    for group, (commit, tree) in SOURCES.items():
        assert index["sources"][group] == {"commit": commit, "tree": tree}
        assert subprocess.check_output(["git", "rev-parse", commit + "^{tree}"], cwd=ROOT).decode().strip() == tree
        for path in (DATA / group).rglob("receipt.json"):
            receipt = json.loads(path.read_bytes())
            assert receipt["source_commit"] == commit and receipt["source_tree"] == tree
            assert receipt["authority_effect"] == "None"
            for command in receipt.get("commands", []):
                assert command["failure"] is None
                for stream in ("stdout", "stderr"):
                    raw = (path.parent / (command["name"] + "." + stream + ".log")).read_bytes()
                    assert sha(raw) == command[stream + "_sha256"]
        for category, driver in (("native", "native_driver.py"), ("bindings", "binding_driver.py"), ("mutations/table-alias", "mutation_driver.py"), ("mutations/restored", "mutation_driver.py")):
            path = DATA / group / category / "receipt.json"
            if group == "cleanup" and category != "native":
                assert not path.exists()
                continue
            assert json.loads(path.read_bytes())["runner_sha256"] == sha((DATA / group / driver).read_bytes())


def test_native_receipts_keep_the_moved_population_and_real_open_registry_gate():
    for group, total, passed in (("cleanup", 187, 187), ("boundary", 231, 230)):
        receipt = read(group + "/native/receipt.json")
        assert receipt["tracked_dirty"] is False and receipt["source_unchanged_after"] is True
        assert sum(p["executed"] for p in receipt["populations"]) == total
        assert sum(p["passed"] for p in receipt["populations"]) == passed
        failures = [n for p in receipt["populations"] for n in p["failing_tests"]]
        assert failures == ([] if group == "cleanup" else ["every_canonical_omega_functional_contract_is_registered"])
        for row in receipt["populations"]:
            stdout = (DATA / group / "native" / (row["name"] + ".stdout.log")).read_text(encoding="utf-8")
            summaries = re.findall(r"test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out;", stdout)
            assert len(summaries) == 1
            label, passed_count, failed, ignored, measured, filtered = summaries[0]
            assert int(passed_count) == row["passed"] and int(failed) == row["failed"]
            assert int(ignored) == int(measured) == int(filtered) == 0
            command = next(c for c in receipt["commands"] if c["name"] == row["name"])
            assert command["exit_code"] == (101 if label == "FAILED" else 0)
        assert next(c for c in receipt["commands"] if c["name"] == "all-target-clippy")["exit_code"] == 0


def test_python_custody_cases_executed_without_setup_or_skip_credit():
    for group, count in (("cleanup", 11), ("boundary", 10)):
        receipt = read(group + "/python/receipt.json")
        cases = list(ET.parse(DATA / group / "python/pytest.junit.xml").iter("testcase"))
        assert receipt["status"] == "PASS" and receipt["tracked_dirty"] is False
        assert receipt["source_unchanged_after"] is True
        assert receipt["pytest"]["workers"] == 8 and receipt["pytest"]["import_mode"] == "importlib"
        assert receipt["pytest"]["counts"]["executed"] == len(cases) == count
        assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)


def test_cargo_table_alias_bypass_failed_a_completed_assertion_and_restored_identical_bytes():
    receipt = read("boundary/mutations/table-alias/receipt.json")
    restored = read("boundary/mutations/restored/receipt.json")
    mutation = receipt["mutation"]
    source = SOURCES["boundary"][0]
    raw = subprocess.check_output(["git", "cat-file", "blob", source + ":" + mutation["path"]], cwd=ROOT)
    assert raw.count(mutation["anchor"].encode()) == 1
    changed = raw.replace(mutation["anchor"].encode(), mutation["applied"].encode())
    assert raw != changed and sha(changed) == mutation["applied_sha256"]
    assert sha(raw) == mutation["original_sha256"] == restored["restoration_sha256"][mutation["path"]]
    assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
    population = receipt["populations"][0]
    assert population["failed"] == population["executed"] == 1 and population["failing_tests"] == [mutation["test"]]
    stdout = (DATA / "boundary/mutations/table-alias/native-witness.stdout.log").read_text(encoding="utf-8")
    stderr = (DATA / "boundary/mutations/table-alias/native-witness.stderr.log").read_text(encoding="utf-8")
    assert "test " + mutation["test"] + " ... FAILED" in stdout
    assert "assertion" in stdout and "ForbiddenPackage" in stdout
    assert "could not compile" not in stderr and "fixture setup failed" not in stdout
    assert restored["status"] == "BYTE_IDENTICAL_RESTORATION_PASSED" and restored["tracked_dirty"] is False
    assert restored["populations"][0]["executed"] == restored["populations"][0]["passed"] == 10


def test_full_input_audit_preserves_unbound_population_and_scoped_nonclaims():
    receipt = read("boundary/bindings/audit/receipt.json")
    inventory = read("boundary/bindings/audit/inventory.json")
    assert receipt["status"] == "STATIC_INCOMPLETE" and receipt["finding_counts"]["UNBOUND_SOURCE"] == 1395
    assert inventory["counts"]["rust_sources"] == 1416 and inventory["counts"]["bindings"] == 21
    excluded = read("index.json")["excluded_inputs"]
    assert len(excluded) == 1 and excluded[0]["sha256"] == receipt["input_sha256"]
    raw = (DATA / "boundary/bindings/audit/native.stdout.log").read_bytes()
    assert sha(raw) == receipt["stdout_sha256"]
    result = json.loads(raw)
    path = "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"
    bindings = json.loads(subprocess.check_output(["git", "cat-file", "blob", SOURCES["boundary"][0] + ":" + path], cwd=ROOT))
    owned = {r["source"] for r in bindings} | {r["document"] for r in bindings}
    assert not [f for f in result["audit"]["findings"] if f["path"] in owned]
    assert result["static_bindings_complete"] is False
