"""Independently check the partial M1 checkpoint and named bypass custody.

Retained failing gates are findings, not exceptions or campaign acceptance.
AuthorityEffect: None.
"""
import hashlib
import json
from pathlib import Path
import re
import xml.etree.ElementTree as ET

import pytest

from anomalon.omega_engine.operations.use_cases.verification.windows_campaign_preflight import git
from anomalon.omega_engine.operations.use_cases.verification.windows_contract_dispatch_probe import (
    test_result as classify_rust_tests,
)

ROOT = Path(__file__).resolve().parents[5]
EVIDENCE = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/projection_key_refusal_001"
SOURCE = "84f85f4f6fbd763a9530002210633bc284ebda8f"
TREE = "e6c1c09e58d6ae52f5d95341e38bee9f71509f6b"
FAILURES = {
    "test_governance_rules", "no_math_contract_is_unbound_beyond_the_recorded_baseline",
    "survey_packet_total_matches_the_corpus", "test_all_workspace_crates_mapped",
    "test_registry_prefixes_and_packets_exist", "lift_license_loads_and_validates",
    "promoted_math_contracts_are_active", "v1_math_urn_dependencies_resolve_to_v1_math_contracts",
    "recent_math_batch_is_v1_and_validates", "the_gate_has_teeth_a_missing_symbol_does_not_resolve",
    "every_v1_rust_binding_symbol_resolves_in_code", "trichotomy_declares_floating_firewall_and_negative_test",
}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def read(directory):
    return json.loads((directory / "receipt.json").read_bytes())


def verify_common(directory, runner):
    receipt = read(directory)
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
    assert git(ROOT, "rev-parse", f"{SOURCE}^{{tree}}").decode().strip() == TREE
    assert receipt["authority_effect"] == "None"
    assert receipt["runner_sha256"] == digest((EVIDENCE / runner).read_bytes())
    assert receipt["build_environment"]["RUSTUP_TOOLCHAIN"] == "stable-x86_64-pc-windows-msvc"
    assert receipt["build_environment"]["CARGO_PROFILE_DEV_DEBUG"] == "0"
    assert receipt["build_environment"]["CARGO_PROFILE_TEST_DEBUG"] == "0"
    for path, expected in receipt["lockfiles"].items():
        assert expected == digest(git(ROOT, "cat-file", "blob", f"{SOURCE}:{path}"))
    assert len({row["name"] for row in receipt["commands"]}) == len(receipt["commands"])
    for row in receipt["commands"]:
        assert row["failure"] is None
        for stream in ("stdout", "stderr"):
            assert row[stream + "_sha256"] == digest((directory / (row["name"] + "." + stream + ".log")).read_bytes())
    return receipt


def test_exact_checkpoint_keeps_the_red_full_package_and_green_scoped_checks():
    directory = EVIDENCE / "exact-source-001"
    receipt = verify_common(directory, "checkpoint_driver.py")
    assert receipt["tracked_dirty"] is False and receipt["untracked_paths"] == []
    assert receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
    commands = {row["name"]: row for row in receipt["commands"]}
    core = classify_rust_tests((directory / "contract-core.stdout.log").read_bytes(),
                              (directory / "contract-core.stderr.log").read_bytes(),
                              commands["contract-core"]["exit_code"])
    assert core == receipt["core_tests"] and core["passed"] == core["executed"] == 82
    assert commands["contracts-all"]["argv"] == ["cargo", "test", "--offline", "--locked",
                                                 "-j", "1", "-p", "omega_contracts", "--no-fail-fast"]
    assert commands["contracts-all"]["exit_code"] == 101
    stdout = (directory / "contracts-all.stdout.log").read_text(encoding="utf-8")
    stderr = (directory / "contracts-all.stderr.log").read_text(encoding="utf-8")
    assert "could not compile" not in stderr
    failures = re.findall(r"^test (\S+) \.\.\. FAILED$", stdout, re.M)
    assert len(failures) == 12 and set(failures) == FAILURES == set(receipt["failing_tests"])
    summaries = re.findall(r"test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out;", stdout)
    observed = [dict(zip(("status", "passed", "failed", "ignored", "measured", "filtered"),
                        [state, *map(int, values)])) for state, *values in summaries]
    assert observed == receipt["contracts_test_summaries"]
    assert sum(row["passed"] for row in observed) == 243
    assert sum(row["failed"] for row in observed) == 12
    assert all(row["ignored"] == row["measured"] == row["filtered"] == 0 for row in observed)
    assert sum(row["passed"] + row["failed"] == 0 for row in observed) == receipt["zero_test_population_count"] == 1
    assert receipt["clippy"] == "PASS" and commands["contracts-clippy"]["exit_code"] == 0
    assert commands["contracts-clippy"]["argv"][-3:] == ["--", "-D", "warnings"]


@pytest.mark.parametrize("name", ["drop-projection-parity-002", "constant-key-fallback"])
def test_each_mutation_changes_a_unique_production_anchor_and_fails_its_witness(name):
    directory = EVIDENCE / ("mutation-" + name)
    receipt = verify_common(directory, "mutation_driver.py")
    mutation = receipt["mutation"]
    original = git(ROOT, "cat-file", "blob", f'{SOURCE}:{mutation["path"]}')
    assert original.count(mutation["anchor"].encode()) == 1
    changed = original.replace(mutation["anchor"].encode(), mutation["applied"].encode())
    assert changed != original
    assert digest(original) == mutation["original_sha256"]
    assert digest(changed) == mutation["observed_sha256"]
    assert receipt["status"] == "INTENDED_ASSERTION_FAILED"
    assert receipt["tracked_dirty"] is True and receipt["untracked_paths"] == []
    assert receipt["source_unchanged_during_test"] is True
    population, = receipt["populations"]
    command = next(row for row in receipt["commands"] if row["name"] == population["name"])
    observed = classify_rust_tests((directory / (population["name"] + ".stdout.log")).read_bytes(),
                                   (directory / (population["name"] + ".stderr.log")).read_bytes(),
                                   command["exit_code"], mutation["expected_failure"])
    assert observed == {key: value for key, value in population.items() if key not in ("name", "binary")}
    assert observed["failed"] == observed["executed"] == observed["collected"] == 1
    assert command["argv"][-2:] == ["--lib", mutation["expected_failure"]]
    assert re.fullmatch("[0-9a-f]{64}", population["binary"]["sha256"])


def test_restored_bytes_and_both_positive_populations_are_bound_to_the_same_source():
    directory = EVIDENCE / "mutation-restored"
    receipt = verify_common(directory, "mutation_driver.py")
    assert receipt["status"] == "RESTORED_PASS" and receipt["source_unchanged_during_test"] is True
    assert receipt["tracked_dirty"] is False and receipt["untracked_paths"] == []
    assert receipt["mutation"] is None
    for path, expected in receipt["restoration_sha256"].items():
        assert digest(git(ROOT, "cat-file", "blob", f"{SOURCE}:{path}")) == expected
    assert len(receipt["restoration_sha256"]) == 2
    assert len(receipt["populations"]) == 2
    for population, expected in zip(receipt["populations"], (12, 8), strict=True):
        command = next(row for row in receipt["commands"] if row["name"] == population["name"])
        observed = classify_rust_tests((directory / (population["name"] + ".stdout.log")).read_bytes(),
                                       (directory / (population["name"] + ".stderr.log")).read_bytes(),
                                       command["exit_code"])
        assert observed["passed"] == observed["executed"] == expected
        assert observed == {key: value for key, value in population.items() if key not in ("name", "binary")}


def test_six_existing_custody_tests_were_executed_at_this_exact_clean_source():
    directory = EVIDENCE / "custody-python-001"
    receipt = read(directory)
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
    assert receipt["status"] == "PASS" and receipt["failure_reasons"] == []
    assert receipt["source_clean_before"] is True and receipt["source_unchanged_after"] is True
    assert receipt["pytest"]["workers"] == 8 and receipt["pytest"]["import_mode"] == "importlib"
    cases = list(ET.parse(directory / "pytest.junit.xml").getroot().iter("testcase"))
    assert len(cases) == 6 and all(case.find("failure") is None and case.find("error") is None
                                  and case.find("skipped") is None for case in cases)
    session = json.loads((directory / "pytest.session.json").read_bytes())
    assert session["role"] == "pytest-controller" and session["testscollected"] == 6 and session["exitstatus"] == 0
    for name, identity in receipt["artifacts"].items():
        raw = (directory / name).read_bytes()
        assert identity == {"bytes": len(raw), "sha256": digest(raw)}
