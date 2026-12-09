"""Custody and independent replay for the complete-input native checkpoint.
This validates artifacts and declared inputs, not compiler attestation or M1 completion.
AuthorityEffect: None.
"""
import json
from pathlib import Path
import xml.etree.ElementTree as ET

import pytest

from anomalon.omega_engine.operations.use_cases.verification import omega_rust_binding_audit as audit
from anomalon.omega_engine.operations.use_cases.verification.windows_campaign_preflight import git
from anomalon.omega_engine.operations.use_cases.verification.windows_contract_dispatch_probe import (
    test_result as classify_rust_tests,
)

ROOT = Path(__file__).resolve().parents[5]
EVIDENCE = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/rust_binding_consumer_001"
SOURCE = "27eedaf93b22e3027461a12085a17e6eb569dd02"
TREE = "842d4e9db7f7188f9d660b665a03fb6a0e43339a"
ANCHOR_PATH = "anomalon/omega_engine/operations/use_cases/verification/omega_rust_binding_audit.py"


def _read(path):
    return json.loads(path.read_bytes())


def _streams(directory, commands):
    assert len({row["name"] for row in commands}) == len(commands)
    for row in commands:
        assert row["failure"] is None
        for stream in ("stdout", "stderr"):
            assert audit.sha256((directory / f'{row["name"]}.{stream}.log').read_bytes()) == row[stream + "_sha256"]


def test_native_checkpoint_keeps_exact_source_build_inputs_and_test_populations():
    directory = EVIDENCE / "exact-source-001"
    receipt = _read(directory / "receipt.json")
    assert receipt["source_commit"] == SOURCE
    assert receipt["source_tree"] == TREE == git(ROOT, "rev-parse", f"{SOURCE}^{{tree}}").decode().strip()
    assert receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_FINDINGS"
    assert receipt["authority_effect"] == "None"
    assert receipt["tracked_dirty"] is False and receipt["untracked_paths"] == []
    assert receipt["runner_sha256"] == audit.sha256((EVIDENCE / "checkpoint_driver.py").read_bytes())
    for path, digest in receipt["lockfiles"].items():
        assert digest == audit.sha256(git(ROOT, "cat-file", "blob", f"{SOURCE}:{path}"))
    _streams(directory, receipt["commands"])
    commands = {row["name"]: row for row in receipt["commands"]}
    targets = [
        ("command-unit", ["--bin", "omega_contract_binding_audit"], 3),
        ("binding-api", ["--test", "source_bindings"], 22),
        ("command-native", ["--test", "source_binding_command"], 4),
    ]
    for (name, target, count), result in zip(targets, receipt["test_populations"], strict=True):
        observed = classify_rust_tests((directory / (name + ".stdout.log")).read_bytes(),
                                       (directory / (name + ".stderr.log")).read_bytes(),
                                       commands[name]["exit_code"])
        assert observed["executed"] == observed["passed"] == count
        assert observed["ignored"] == observed["failed"] == observed["filtered_out"] == 0
        assert result == {"target": target, **observed}
        assert commands[name]["argv"] == ["cargo", "test", "--offline", "--locked", "-j", "1",
                                           "-p", "omega_contracts", *target]
    assert commands["whole-population"]["exit_code"] == 1
    assert receipt["population"]["status"] == "STATIC_INCOMPLETE"


def test_full_population_input_regenerates_from_pinned_git_not_published_rows():
    directory = EVIDENCE / "exact-source-001/population"
    inventory, raw_input = audit.prepare_input(ROOT, SOURCE)
    assert inventory == _read(directory / "inventory.json")
    paths = git(ROOT, "ls-tree", "-r", "--name-only", "-z", SOURCE).decode().split("\0")[:-1]
    expected_sources = sorted(path for path in paths if path.lower().endswith(".rs"))
    assert [row["path"] for row in inventory["sources"]] == expected_sources
    assert inventory["counts"] == {"rust_sources": 1412, "governance_yaml": 767,
                                  "native_documents": 104, "bindings": 5}
    receipt = _read(directory / "receipt.json")
    assert receipt["input_sha256"] == audit.sha256(raw_input)
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
    result = audit.validate_native_output(inventory, raw_input, (directory / "native.stdout.log").read_bytes(), 1)
    assert result["static_bindings_complete"] is False
    assert len(result["audit"]["checked_bindings"]) == 5
    assert sum(row["code"] == "UNBOUND_SOURCE" for row in result["audit"]["findings"]) == 1407
    checkpoint = _read(EVIDENCE / "exact-source-001/receipt.json")
    assert checkpoint["native_binary"] == receipt["native_binary"]
    assert checkpoint["population"]["receipt_sha256"] == audit.sha256((directory / "receipt.json").read_bytes())
    assert checkpoint["population"]["inventory_sha256"] == audit.sha256((directory / "inventory.json").read_bytes())
    for stream in ("stdout", "stderr"):
        assert receipt[stream + "_sha256"] == audit.sha256((directory / ("native." + stream + ".log")).read_bytes())


def test_python_checkpoint_counts_come_from_raw_junit_and_controller_collection():
    directory = EVIDENCE / "python-exact-001"
    receipt = _read(directory / "receipt.json")
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
    assert receipt["status"] == "PASS" and receipt["failure_reasons"] == []
    assert receipt["source_clean_before"] is True and receipt["source_unchanged_after"] is True
    assert receipt["pytest"]["workers"] == 8 and receipt["pytest"]["import_mode"] == "importlib"
    assert receipt["scope"]["selected_count"] == 3
    cases = list(ET.parse(directory / "pytest.junit.xml").getroot().iter("testcase"))
    assert len(cases) == 176
    assert len({(case.attrib["classname"], case.attrib["name"]) for case in cases}) == 176
    assert all(case.find("failure") is None and case.find("error") is None
               and case.find("skipped") is None for case in cases)
    session = _read(directory / "pytest.session.json")
    assert session["role"] == "pytest-controller" and session["testscollected"] == 176
    assert session["exitstatus"] == 0
    assert receipt["pytest"]["counts"]["collected"] == receipt["pytest"]["counts"]["executed"] == 176
    assert receipt["pytest"]["counts"]["passed"] == 176
    _streams(directory, receipt["commands"])
    for name, identity in receipt["artifacts"].items():
        raw = (directory / name).read_bytes()
        assert identity == {"bytes": len(raw), "sha256": audit.sha256(raw)}


@pytest.mark.parametrize("name,anchor,mutated,expected_test", [
    ("drop-external",
     '    rust_paths = sorted(path for path in entries if path.lower().endswith(".rs"))',
     '    rust_paths = sorted(path for path in entries if path.startswith(WORKSPACE) and path.lower().endswith(".rs"))',
     "test_complete_population_is_not_inferred_from_reviewed_rows"),
    ("drop-obligations",
     "    if observed_obligations != expected_obligations:",
     "    if False and observed_obligations != expected_obligations:",
     "test_unexecuted_obligations_cannot_disappear_or_be_promoted[remove-NATIVE_EXECUTION_OBLIGATION_POPULATION_MISMATCH]"),
])
def test_each_bypass_binds_an_actual_production_change_and_named_assertion(name, anchor, mutated, expected_test):
    original = git(ROOT, "cat-file", "blob", f"{SOURCE}:{ANCHOR_PATH}")
    assert original.count(anchor.encode()) == 1
    changed = original.replace(anchor.encode(), mutated.encode())
    assert changed != original
    directory = EVIDENCE / ("mutation-" + name)
    receipt = _read(directory / "receipt.json")
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
    assert receipt["production_path"] == ANCHOR_PATH
    assert receipt["original_sha256"] == audit.sha256(original)
    assert receipt["observed_sha256"] == audit.sha256(changed)
    assert receipt["status"] == "INTENDED_ASSERTION_FAILED"
    assert receipt["source_unchanged_during_test"] is True
    _streams(directory, receipt["commands"])
    assert receipt["commands"][0]["exit_code"] == 1
    assert receipt["junit_sha256"] == audit.sha256((directory / "pytest.junit.xml").read_bytes())
    cases = list(ET.parse(directory / "pytest.junit.xml").getroot().iter("testcase"))
    assert len(cases) == receipt["collected"] == receipt["executed"] == receipt["failed"] == 1
    assert cases[0].attrib["name"] == expected_test
    assert cases[0].find("error") is None and cases[0].find("skipped") is None
    failure = cases[0].find("failure")
    assert failure is not None and ("AssertionError" in failure.text or "DID NOT RAISE" in failure.text)


def test_both_bypass_witnesses_pass_after_byte_identical_restoration():
    directory = EVIDENCE / "mutation-restored"
    receipt = _read(directory / "receipt.json")
    original = git(ROOT, "cat-file", "blob", f"{SOURCE}:{ANCHOR_PATH}")
    assert receipt["original_sha256"] == receipt["observed_sha256"] == audit.sha256(original)
    assert receipt["status"] == "RESTORED_PASS" and receipt["source_unchanged_during_test"] is True
    assert receipt["collected"] == receipt["executed"] == 2 and receipt["failed"] == 0
    cases = list(ET.parse(directory / "pytest.junit.xml").getroot().iter("testcase"))
    assert len(cases) == 2
    assert all(case.find("failure") is None and case.find("error") is None and case.find("skipped") is None for case in cases)
    _streams(directory, receipt["commands"])
    assert receipt["commands"][0]["exit_code"] == 0
