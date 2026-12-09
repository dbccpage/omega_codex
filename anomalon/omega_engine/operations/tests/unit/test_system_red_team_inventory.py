"""The audit inventory must fail closed and must not execute its subjects."""

import ast
import copy
import json

import pytest

from anomalon.omega_engine.operations.use_cases.verification.system_red_team import inventory as inv


def sample():
    file = {
        "path": "source.py", "sha256": "a" * 64, "blob_oid": "b" * 40,
        "roles": ["code"], "owner": "UNASSIGNED:root", "attack_lanes": ["type-boundary"],
        "dependency_edges": [],
    }
    header = {
        "schema": inv.SCHEMA, "authority_effect": "None",
        "counts": {"files": 1, "tracked_files": 1, "static_observations": 0,
                   "static_test_candidates": 0, "contract_document_candidates": 0},
    }
    return header, file


def payload(header, file):
    return {**{name: b"" for name in inv.OUTPUTS},
            "inventory.jsonl": inv.encoded(header) + inv.encoded(file)}


def test_valid_nonempty_structure():
    inv.validate(payload(*sample()))


@pytest.mark.parametrize("mutation,expected", [
    ("hash", "INCOMPLETE_FILE_BINDING"),
    ("lanes", "INCOMPLETE_FILE_BINDING"),
    ("owner", "INCOMPLETE_FILE_BINDING"),
    ("edge", "BROKEN_EDGE"),
    ("count", "DENOMINATOR_MISMATCH"),
    ("authority", "HEADER_BINDING"),
])
def test_isolated_integrity_mutations(mutation, expected):
    header, file = sample()
    if mutation == "hash":
        file["sha256"] = ""
    elif mutation == "lanes":
        file["attack_lanes"] = []
    elif mutation == "owner":
        file["owner"] = ""
    elif mutation == "edge":
        file["dependency_edges"] = [{"kind": "python_import", "target": "missing.py"}]
    elif mutation == "count":
        header["counts"]["tracked_files"] = 0
    else:
        header["authority_effect"] = "Granted"
    with pytest.raises(ValueError, match=expected):
        inv.validate(payload(header, file))


def test_empty_and_duplicate_scope_refused():
    header, file = sample()
    raw = payload(header, file)
    raw["inventory.jsonl"] = inv.encoded(header)
    with pytest.raises(ValueError, match="EMPTY_SCOPE"):
        inv.validate(raw)
    raw["inventory.jsonl"] = inv.encoded(header) + inv.encoded(file) * 2
    with pytest.raises(ValueError, match="DUPLICATE_OR_UNSORTED_PATH"):
        inv.validate(raw)


def test_static_scanner_finds_real_tautology_without_executing_source():
    raw = b"raise RuntimeError('DO NOT EXECUTE')\ndef test_bad():\n    assert x or True\n"
    findings, candidates = inv.python_scan("test_input.py", raw, set())
    assert any(r["code"] == "TAUTOLOGICAL_OR_TRUE" for r in findings)
    assert candidates[0]["execution_status"] == "NOT_COLLECTED"
    good, _ = inv.python_scan("test_good.py", b"def test_good():\n    assert answer == 7\n", set())
    assert not any(r["code"] == "TAUTOLOGICAL_OR_TRUE" for r in good)


def test_parse_failure_is_not_empty_clean_result():
    findings, tests = inv.python_scan("broken.py", b"def (", set())
    assert findings[0]["code"] == "PYTHON_PARSE_REFUSED"
    assert tests == []


def test_contract_python_retains_code_role():
    assert "code" in inv.roles("omega_engine_governance/contracts/schema.py", "contract_or_packet")


def test_literal_http_routes_are_observations_not_exploit_claims():
    findings, _ = inv.python_scan("api.py", b"@app.post('/run')\ndef run(): pass\n", set())
    route = next(r for r in findings if r["code"] == "HTTP_ROUTE")
    assert route["detail"] == "POST /run"
    assert route["status"] == "REVIEW_REQUIRED"
