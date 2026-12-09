"""Custody for the canonical-consumer checkpoint, not operational acceptance."""
import hashlib
import json
from pathlib import Path
import xml.etree.ElementTree as ET

import pytest

from anomalon.omega_engine.operations.use_cases.verification.windows_campaign_preflight import git
from anomalon.omega_engine.operations.use_cases.verification.windows_contract_dispatch_probe import (
    test_result as classify_rust_tests,
)

ROOT = Path(__file__).resolve().parents[5]
EVIDENCE = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/canonical_consumer_gates_001"
SOURCE = "0893132095c4506fc7f1162d214728c7fe36a5ba"
TREE = "e63aec58bbb89749928db1bce25cd443e90519f2"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def receipt(directory, driver):
    row = json.loads((directory / "receipt.json").read_bytes())
    assert row["source_commit"] == SOURCE and row["source_tree"] == TREE
    assert git(ROOT, "rev-parse", f"{SOURCE}^{{tree}}").decode().strip() == TREE
    assert row["authority_effect"] == "None" and row["untracked_paths"] == []
    assert row["runner_sha256"] == sha((EVIDENCE / driver).read_bytes())
    for path, digest in row["lockfiles"].items():
        assert digest == sha(git(ROOT, "cat-file", "blob", f"{SOURCE}:{path}"))
    for command in row["commands"]:
        assert command["failure"] is None
        for stream in ("stdout", "stderr"):
            assert command[stream + "_sha256"] == sha((directory / (command["name"] + "." + stream + ".log")).read_bytes())
    return row


def population(directory, row, item, expected_failure=None):
    command = next(command for command in row["commands"] if command["name"] == item["name"])
    observed = classify_rust_tests((directory / (item["name"] + ".stdout.log")).read_bytes(),
                                   (directory / (item["name"] + ".stderr.log")).read_bytes(),
                                   command["exit_code"], expected_failure)
    assert observed == {key: value for key, value in item.items() if key not in ("name", "binary")}
    assert command["argv"][:9] == ["cargo", "test", "--offline", "--locked", "-j", "1", "-p", "omega_contracts", "--test"]
    assert len(item["binary"]["sha256"]) == 64
    return observed


def test_canonical_checkpoint_retains_three_failures_and_complete_selected_populations():
    directory = EVIDENCE / "exact-source-001"
    row = receipt(directory, "checkpoint_driver.py")
    assert row["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
    assert row["tracked_dirty"] is False and row["source_unchanged_after"] is True
    assert row["clippy"] == "PASS"
    expected = [
        ("packet_coverage_test", 6, {"test_all_workspace_crates_mapped", "test_registry_prefixes_and_packets_exist"}),
        ("v1_core_lifts", 2, set()),
        ("v1_rust_binding_conformance", 7, {"every_v1_rust_binding_symbol_resolves_in_code"}),
    ]
    for item, (name, count, failures) in zip(row["populations"], expected, strict=True):
        assert item["name"] == name
        result = population(directory, row, item, next(iter(sorted(failures)), None))
        assert result["executed"] == result["collected"] == count
        assert set(result["failing_tests"]) == failures
        assert result["ignored"] == result["filtered_out"] == 0
    clippy = next(command for command in row["commands"] if command["name"] == "contracts-clippy")
    assert clippy["exit_code"] == 0 and clippy["argv"][-3:] == ["--", "-D", "warnings"]
    raw = (directory / "packet_coverage_test.stdout.log").read_text(encoding="utf-8")
    members = {line.split(": ", 1)[1] for line in raw.splitlines() if line.startswith("UNMAPPED_WORKSPACE_MEMBER:")}
    assert len(members) == 39 and "omega_engine/crates_rs/omega_contracts" in members
    assert all(member.startswith("omega_engine/crates_rs/") for member in members)


@pytest.mark.parametrize("name,expected", [
    ("partial-mapping", "whole_member_mapping_is_required_and_missing_members_remain_failures"),
    ("nested-symbol", "comments_strings_and_nested_modules_are_not_top_level_bindings"),
])
def test_active_gate_mutations_have_unique_source_anchors_and_named_assertions(name, expected):
    directory = EVIDENCE / ("mutation-" + name)
    row = receipt(directory, "mutation_driver.py")
    assert row["status"] == "INTENDED_ASSERTION_FAILED" and row["tracked_dirty"] is True
    assert row["source_unchanged_during_test"] is True
    mutation = row["mutation"]
    original = git(ROOT, "cat-file", "blob", f'{SOURCE}:{mutation["path"]}')
    assert original.count(mutation["anchor"].encode()) == 1
    changed = original.replace(mutation["anchor"].encode(), mutation["applied"].encode())
    assert changed != original and sha(original) == mutation["original_sha256"]
    assert sha(changed) == mutation["observed_sha256"] and mutation["expected_failure"] == expected
    item, = row["populations"]
    result = population(directory, row, item, expected)
    assert result["failed"] == result["executed"] == result["collected"] == 1


def test_both_gate_sources_were_restored_byte_identically_and_witnesses_passed():
    directory = EVIDENCE / "mutation-restored"
    row = receipt(directory, "mutation_driver.py")
    assert row["status"] == "RESTORED_PASS" and row["tracked_dirty"] is False
    assert row["source_unchanged_during_test"] is True and row["mutation"] is None
    assert len(row["restoration_sha256"]) == 2 and len(row["populations"]) == 2
    for path, expected in row["restoration_sha256"].items():
        assert sha(git(ROOT, "cat-file", "blob", f"{SOURCE}:{path}")) == expected
    for item in row["populations"]:
        result = population(directory, row, item)
        assert result["passed"] == result["executed"] == 1 and result["failed"] == 0


def test_previous_projection_custody_population_was_replayed_at_the_new_clean_source():
    directory = EVIDENCE / "custody-python-001"
    row = json.loads((directory / "receipt.json").read_bytes())
    assert row["source_commit"] == SOURCE and row["source_tree"] == TREE
    assert row["status"] == "PASS" and row["failure_reasons"] == []
    assert row["source_clean_before"] is True and row["source_unchanged_after"] is True
    assert row["pytest"]["workers"] == 8 and row["pytest"]["import_mode"] == "importlib"
    cases = list(ET.parse(directory / "pytest.junit.xml").getroot().iter("testcase"))
    assert len(cases) == 5 and all(case.find("failure") is None and case.find("error") is None
                                  and case.find("skipped") is None for case in cases)
    session = json.loads((directory / "pytest.session.json").read_bytes())
    assert session["role"] == "pytest-controller" and session["testscollected"] == 5 and session["exitstatus"] == 0
    for name, identity in row["artifacts"].items():
        raw = (directory / name).read_bytes()
        assert identity == {"bytes": len(raw), "sha256": sha(raw)}
