"""Receipt regressions for the Gaussian checker; no mathematical status changes.

AuthorityEffect: None. The expensive symbolic report is computed once. Each case
then exercises main() with an altered receipt or report, including malformed input.
"""
from __future__ import annotations

import copy
import importlib.util
import json
from pathlib import Path
import sys

import pytest


@pytest.fixture(scope="module")
def checker_and_report():
    source = Path(__file__).with_name("gaussian_normalised_counterexample_check.py")
    spec = importlib.util.spec_from_file_location("gaussian_receipt_under_test", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    report = module.run()
    assert report["passed"] is True
    return module, report


def invoke(module, report, path, monkeypatch, capsys):
    monkeypatch.setattr(module, "run", lambda: copy.deepcopy(report))
    monkeypatch.setattr(sys, "argv", [module.SCRIPT_NAME, "--check-receipt", str(path)])
    code = module.main()
    return code, json.loads(capsys.readouterr().out)


@pytest.mark.parametrize("recorded", [{}, [], None, False, 0, "", True, 1, ["not", "an", "object"]])
def test_false_valued_and_non_object_receipts_fail(recorded, checker_and_report, tmp_path, monkeypatch, capsys):
    module, report = checker_and_report
    path = tmp_path / "receipt.json"
    path.write_text(json.dumps(recorded), encoding="utf-8")
    code, result = invoke(module, report, path, monkeypatch, capsys)
    assert code == 1
    assert result["current"] is False
    assert result["problems"]


@pytest.mark.parametrize(
    "field",
    ["authority_effect", "script", "script_sha256", "script_sha256_note", "unverified_metadata",
     "assertion_set", "checks", "passed", "scope"],
)
@pytest.mark.parametrize("change", ["missing", "altered"])
def test_missing_or_altered_bound_fields_fail(field, change, checker_and_report, tmp_path, monkeypatch, capsys):
    module, report = checker_and_report
    recorded = module.receipt_for(report, module.own_digest())
    if change == "missing":
        del recorded[field]
    else:
        recorded[field] = "incorrect"
    path = tmp_path / "receipt.json"
    path.write_text(json.dumps(recorded), encoding="utf-8")
    code, result = invoke(module, report, path, monkeypatch, capsys)
    assert code == 1 and result["current"] is False


def test_matching_receipt_passes(checker_and_report, tmp_path, monkeypatch, capsys):
    module, report = checker_and_report
    path = tmp_path / "receipt.json"
    path.write_text(json.dumps(module.receipt_for(report, module.own_digest())), encoding="utf-8")
    code, result = invoke(module, report, path, monkeypatch, capsys)
    assert code == 0 and result == {"current": True, "problems": []}


@pytest.mark.parametrize("content", [None, "{broken"])
def test_unreadable_receipt_fails(content, checker_and_report, tmp_path, monkeypatch, capsys):
    module, report = checker_and_report
    path = tmp_path / "receipt.json"
    if content is not None:
        path.write_text(content, encoding="utf-8")
    code, result = invoke(module, report, path, monkeypatch, capsys)
    assert code == 1 and result["current"] is False


def test_boolean_result_cannot_be_replaced_by_integer(checker_and_report, tmp_path, monkeypatch, capsys):
    module, report = checker_and_report
    recorded = module.receipt_for(copy.deepcopy(report), module.own_digest())
    recorded["checks"][0]["passed"] = 1
    path = tmp_path / "receipt.json"
    path.write_text(json.dumps(recorded), encoding="utf-8")
    code, result = invoke(module, report, path, monkeypatch, capsys)
    assert code == 1 and result["current"] is False


def test_matching_failed_report_is_refused(checker_and_report, tmp_path, monkeypatch, capsys):
    module, report = checker_and_report
    failed = copy.deepcopy(report)
    failed["passed"] = False
    path = tmp_path / "receipt.json"
    path.write_text(json.dumps(module.receipt_for(failed, module.own_digest())), encoding="utf-8")
    code, result = invoke(module, failed, path, monkeypatch, capsys)
    assert code == 1 and result["current"] is False

def test_every_receipt_field_is_bound_or_named_unverified(checker_and_report):
    module, report = checker_and_report
    recorded = module.receipt_for(report, module.own_digest())
    assert recorded["unverified_metadata"] == list(module.UNVERIFIED_METADATA) == ["python", "sympy"]
    assert set(module.UNVERIFIED_METADATA) <= set(recorded)


def test_added_field_fails(checker_and_report, tmp_path, monkeypatch, capsys):
    module, report = checker_and_report
    recorded = module.receipt_for(report, module.own_digest())
    recorded["note"] = "added after the run"
    path = tmp_path / "receipt.json"
    path.write_text(json.dumps(recorded), encoding="utf-8")
    code, result = invoke(module, report, path, monkeypatch, capsys)
    assert code == 1 and result["current"] is False


@pytest.mark.parametrize("field", ["python", "sympy"])
def test_other_environment_version_is_reported_not_compared(field, checker_and_report, tmp_path, monkeypatch, capsys):
    module, report = checker_and_report
    recorded = module.receipt_for(report, module.own_digest())
    recorded[field] = "0.0.0"
    path = tmp_path / "receipt.json"
    path.write_text(json.dumps(recorded), encoding="utf-8")
    code, result = invoke(module, report, path, monkeypatch, capsys)
    assert code == 0 and result["current"] is True
    assert result["unverified_metadata_differs"][field]["recorded"] == "0.0.0"


@pytest.mark.parametrize("field", ["python", "sympy"])
@pytest.mark.parametrize("value", [None, 3, "", ["1.14.0"]])
def test_environment_version_must_be_a_string(field, value, checker_and_report, tmp_path, monkeypatch, capsys):
    module, report = checker_and_report
    recorded = module.receipt_for(report, module.own_digest())
    recorded[field] = value
    path = tmp_path / "receipt.json"
    path.write_text(json.dumps(recorded), encoding="utf-8")
    code, result = invoke(module, report, path, monkeypatch, capsys)
    assert code == 1 and result["current"] is False
