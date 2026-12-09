"""A removed or unexecuted adversarial case can never establish a fix."""

import copy

import pytest

from anomalon.omega_engine.operations.use_cases.verification.system_red_team.compare import compare, load_receipt


def receipt(status="FAIL"):
    return {
        "schema": "omega.system-red-team.attacks.v1", "authority_effect": "None",
        "subject_commit": "a" * 40, "harness_commit": "b" * 40,
        "source_clean": True, "source_state_unchanged": True,
        "execution_status": "EXECUTED",
        "cases": [{"id": "RT-001", "execution_status": "EXECUTED",
                   "witness_definition_sha256": "c" * 64,
                   "security_status": status, "positive_control": "PASS",
                   "recovery_status": "PASS"}],
    }


def test_fail_to_pass_requires_recovery_and_positive_control():
    old, new = receipt(), receipt("PASS")
    assert compare(old, new)["cases"][0]["status"] == "FIXED"
    for key in ("positive_control", "recovery_status"):
        bad = copy.deepcopy(new)
        bad["cases"][0][key] = "UNVERIFIED"
        assert compare(old, bad)["cases"][0]["status"] == "UNVERIFIED"


def test_unchanged_failure_and_regression_are_distinct():
    assert compare(receipt(), receipt())["cases"][0]["status"] == "STILL_FAILING"
    assert compare(receipt("PASS"), receipt())["cases"][0]["status"] == "REGRESSED"


def test_deleted_case_is_not_a_fix():
    after = receipt("PASS")
    after["cases"][0]["id"] = "RT-002"
    result = compare(receipt(), after)
    assert result["cases"][0] == {"id": "RT-001", "status": "UNVERIFIED"}
    assert result["removed_cases"] == ["RT-001"]


def test_changed_test_definition_is_not_a_fix():
    after = receipt("PASS")
    after["cases"][0]["witness_definition_sha256"] = "d" * 64
    assert compare(receipt(), after)["cases"][0]["status"] == "UNVERIFIED"


@pytest.mark.parametrize("field", ["source_clean", "source_state_unchanged", "execution_status"])
def test_dirty_or_incomplete_receipt_cannot_establish_a_fix(field):
    after = receipt("PASS")
    after[field] = False
    with pytest.raises(ValueError, match="CLEAN_COMPLETED"):
        compare(receipt(), after)


def test_missing_original_positive_control_is_not_a_fix():
    before = receipt()
    before["cases"][0]["positive_control"] = "UNVERIFIED"
    assert compare(before, receipt("PASS"))["cases"][0]["status"] == "UNVERIFIED"


@pytest.mark.parametrize("raw", [b'{"status":"FAIL","status":"PASS"}', b'{"count":NaN}'])
def test_ambiguous_or_nonfinite_receipt_refuses(raw):
    with pytest.raises(ValueError):
        load_receipt(raw)


@pytest.mark.parametrize("mutation", ["duplicate", "empty", "identity", "authority", "status"])
def test_malformed_receipts_refuse(mutation):
    bad = receipt()
    if mutation == "duplicate":
        bad["cases"] *= 2
    elif mutation == "empty":
        bad["cases"] = []
    elif mutation == "identity":
        bad["subject_commit"] = "main"
    elif mutation == "authority":
        bad["authority_effect"] = "Granted"
    else:
        bad["cases"][0]["security_status"] = "GREEN_ENOUGH"
    with pytest.raises(ValueError):
        compare(receipt(), bad)
