"""Custody checks for a finite declaration checkpoint, including its red gates."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[5]
DATA = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/math_declaration_gate_001"
SOURCE = "25c507f2815fabdc8d90c395e3f4308056802e19"
TREE = "87ade5671418c60b69778d8fc3e8d5ed24aca585"


def read(path):
    return json.loads((DATA / path).read_bytes())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(path):
    return subprocess.check_output(["git", "cat-file", "blob", f"{SOURCE}:{path}"], cwd=ROOT)


def test_index_is_complete_and_raw_command_custody_is_source_bound():
    index = read("index.json")
    assert index["tested_source"] == SOURCE and index["authority_effect"] == "None"
    actual = sorted(p.relative_to(DATA).as_posix() for p in DATA.rglob("*") if p.is_file() and p.name != "index.json")
    assert [r["path"] for r in index["files"]] == actual
    assert len(actual) == len(set(actual)) > 0
    for row in index["files"]:
        path = DATA / row["path"]
        assert path.resolve().is_relative_to(DATA)
        raw = path.read_bytes()
        assert sha(raw) == row["sha256"] and len(raw) == row["bytes"]
    for relative in ["checkpoint", "python", *["mutations/" + c for c in ("review-debate", "firewall-law", "lifecycle", "schema-drop", "restored")]]:
        receipt = read(relative + "/receipt.json")
        assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
        assert receipt["authority_effect"] == "None"
        if relative != "python":
            driver = "checkpoint_driver.py" if relative == "checkpoint" else "mutation_driver.py"
            assert receipt["runner_sha256"] == sha((DATA / driver).read_bytes())
        for command in receipt["commands"]:
            assert command["failure"] is None
            for stream in ("stdout", "stderr"):
                assert sha((DATA / relative / f"{command['name']}.{stream}.log").read_bytes()) == command[f"{stream}_sha256"]


def test_completed_native_populations_preserve_three_actual_failures():
    receipt = read("checkpoint/receipt.json")
    assert receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
    assert receipt["tracked_dirty"] is False and receipt["source_unchanged_after"] is True
    executed, failed = 0, 0
    for row in receipt["populations"]:
        raw = (DATA / f"checkpoint/{row['name']}.stdout.log").read_text(encoding="utf-8")
        matches = re.findall(r"test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out;", raw)
        assert len(matches) == 1
        label, passed, failures, ignored, measured, filtered = matches[0]
        assert int(passed) == row["passed"] and int(failures) == row["failed"]
        assert int(ignored) == int(measured) == 0 and int(filtered) == row["filtered_out"]
        assert row["executed"] == int(passed) + int(failures)
        names = re.findall(r"^test (.+) \.\.\. FAILED$", raw, re.MULTILINE)
        assert sorted(names) == sorted(row["failing_tests"])
        command = next(c for c in receipt["commands"] if c["name"] == row["name"])
        assert command["exit_code"] == (101 if label == "FAILED" else 0)
        executed += row["executed"]
        failed += row["failed"]
    assert executed == 32 and failed == 3
    math = next(r for r in receipt["populations"] if r["name"] == "math-population")
    assert set(math["failing_tests"]) == {
        "promoted_math_contracts_are_active", "recent_math_batch_is_v1_and_validates",
        "v1_math_urn_dependencies_resolve_to_v1_math_contracts",
    }
    assert next(r for r in receipt["populations"] if r["name"] == "functional-trichotomy")["filtered_out"] == 167
    assert receipt["clippy"] == "PASS"


def test_python_population_has_no_silent_skips_or_setup_credit():
    receipt = read("python/receipt.json")
    cases = list(ET.parse(DATA / "python/pytest.junit.xml").iter("testcase"))
    assert receipt["status"] == "PASS" and receipt["tracked_dirty"] is False
    assert receipt["pytest"]["workers"] == 8 and receipt["pytest"]["import_mode"] == "importlib"
    assert len(cases) == receipt["pytest"]["counts"]["executed"] == read("python/pytest.session.json")["testscollected"] == 103
    assert all(c.find("failure") is None and c.find("error") is None and c.find("skipped") is None for c in cases)


def test_four_mutants_change_exact_anchors_and_restore_identical_bytes():
    restored = read("mutations/restored/receipt.json")
    assert restored["status"] == read("mutations/journal.json")["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
    assert restored["tracked_dirty"] is False
    assert sum(r["executed"] for r in restored["populations"]) == 61
    assert all(r["failed"] == 0 for r in restored["populations"])
    for case in ("review-debate", "firewall-law", "lifecycle", "schema-drop"):
        receipt = read(f"mutations/{case}/receipt.json")
        mutation = receipt["mutation"]
        raw = blob(mutation["path"])
        assert raw.count(mutation["anchor"].encode()) == 1
        changed = raw.replace(mutation["anchor"].encode(), mutation["applied"].encode())
        assert changed != raw
        assert sha(raw) == mutation["original_sha256"] == restored["restoration_sha256"][mutation["path"]]
        assert sha(changed) == mutation["applied_sha256"]
        assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
        row = receipt["populations"][0]
        assert row["executed"] == row["failed"] == 1 and row["failing_tests"] == [mutation["expected_failure"]]
        if case == "review-debate":
            cases = list(ET.parse(DATA / f"mutations/{case}/pytest.junit.xml").iter("testcase"))
            assert len(cases) == 1 and cases[0].find("failure") is not None
            assert cases[0].find("error") is None and cases[0].find("skipped") is None
        else:
            stdout = (DATA / f"mutations/{case}/rust-witness.stdout.log").read_text(encoding="utf-8")
            assert f"test {mutation['expected_failure']} ... FAILED" in stdout
            assert "test result: FAILED. 0 passed; 1 failed; 0 ignored" in stdout


def test_complete_input_audit_keeps_all_unbound_sources_visible():
    inventory = read("checkpoint/binding-audit/inventory.json")
    receipt = read("checkpoint/binding-audit/receipt.json")
    assert inventory["counts"] == {"rust_sources": 1414, "governance_yaml": 774, "native_documents": 110, "bindings": 11}
    assert receipt["status"] == "STATIC_INCOMPLETE" and receipt["finding_counts"]["UNBOUND_SOURCE"] == 1403
    assert read("index.json")["excluded_native_input"]["sha256"] == receipt["input_sha256"]
    raw = (DATA / "checkpoint/binding-audit/native.stdout.log").read_bytes()
    assert sha(raw) == receipt["stdout_sha256"]
    native = json.loads(raw)
    assert native["static_bindings_complete"] is False
    bindings = json.loads(blob("omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"))
    reviewed = {b["source"] for b in bindings} | {b["document"] for b in bindings}
    assert not [f for f in native["audit"]["findings"] if f["path"] in reviewed]
