"""Independent finite fixture calculations and native migration custody."""
import hashlib
import json
from pathlib import Path
import re
from fractions import Fraction

from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document

ROOT = Path(__file__).resolve().parents[3]
FIXTURES = ROOT / "omega_engine/crates_rs/tests/omega_functional/fixtures/conformance"
BINDINGS = ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"


def read(name):
    return json.loads((FIXTURES / name).read_bytes())


def dot(left, right):
    assert len(left) == len(right)
    return sum((Fraction(a) * Fraction(b) for a, b in zip(left, right)), Fraction(0))


def test_gamma2_fixture_expectations_are_independent_finite_matrix_calculations():
    doc = read("08_gamma2_cochain_refusal.json")
    assert doc["schema_version"] == "omega.functional.gamma2-fixtures.v1"
    assert doc["authority_effect"] == "None" and doc["weight_profile_id"] == "unit_weights_v1"
    assert [c["id"] for c in doc["cases"]] == ["closed", "open_negative_coordinate", "non_cochain"]
    for case in doc["cases"]:
        data, expected = case["input"], case["expected"]
        assert data["d0"] == [[1], [0]]
        chain_product = [dot(row, [1, 0]) for row in data["d1"]]
        valid = all(value == 0 for value in chain_product)
        assert valid is expected["cochain_ok"]
        if valid:
            assert sum(abs(dot(row, data["residual"])) for row in data["d1"]) == expected["value"]
        else:
            assert expected["value"] is None and chain_product == [1]


def test_trichotomy_fixture_verdicts_follow_axis_distance_and_matching_bounds():
    doc = read("09_trichotomy.json")
    assert doc["schema_version"] == "omega.functional.trichotomy-fixtures.v1"
    assert doc["authority_effect"] == "None" and doc["weight_profile_id"] == "unit_weights_v1"
    assert [c["id"] for c in doc["cases"]] == ["exact", "closed_residual", "active_closure"]
    for case in doc["cases"]:
        data = case["input"]
        # This exact finite fixture family has im(d0) = the first coordinate axis.
        assert data["d0"] == [[1], [0]] and data["weights"] == [1, 1]
        expected_distance = abs(Fraction(data["omega"][1]))
        assert expected_distance == data["reported_value"]
        primal = [Fraction(v) - dot(row, data["alpha"]) for v, row in zip(data["omega"], data["d0"])]
        assert primal == data["primal_residual"]
        assert sum(abs(v) for v in primal) == expected_distance
        assert dot(data["dual_witness"], [1, 0]) == 0
        assert all(abs(v) <= 1 for v in data["dual_witness"])
        assert dot(data["dual_witness"], data["omega"]) == expected_distance
        assert all(dot(row, [1, 0]) == 0 for row in data["d1"])
        closure = sum(abs(dot(row, primal)) for row in data["d1"])
        verdict = "ExactRepair" if expected_distance == 0 else "StabilizedSurvivor" if closure == 0 else "OpenObstruction"
        assert verdict == case["expected"]


def test_repaired_native_files_have_pinned_scoped_contracts_and_real_test_names():
    rows = json.loads(BINDINGS.read_bytes())
    expected = {"src/observer_comparison.rs", "tests/functional_boundary.rs", "tests/conformance_gamma2_trichotomy.rs"}
    selected = [r for r in rows if r["source"].removeprefix("omega_engine/crates_rs/omega_functional/") in expected]
    assert len(selected) == 3
    for row in selected:
        source = (ROOT / row["source"]).read_bytes()
        raw = (ROOT / row["document"]).read_bytes()
        assert hashlib.sha256(source).hexdigest() == row["source_sha256"]
        assert hashlib.sha256(raw).hexdigest() == row["document_sha256"]
        doc = _document(raw, row["document"])
        assert doc["file"] == row["declared_file"] and doc["contract_id"] == row["contract_id"]
        assert doc["authority_effect"] == "none" and doc["does_not_own"]
        text = source.decode("utf-8")
        for node in doc["required_tests"]:
            assert re.search(r"#\[test\]\s*fn\s+" + re.escape(node.rsplit("::", 1)[-1]) + r"\(", text)
        assert all(marker in text for marker in doc["required_substrings"])


def test_no_repaired_fixture_or_contract_reader_uses_retired_paths():
    base = ROOT / "omega_engine/crates_rs/omega_functional/tests"
    boundary = (base / "functional_boundary.rs").read_text(encoding="utf-8")
    gamma = (base / "conformance_gamma2_trichotomy.rs").read_text(encoding="utf-8")
    assert "crates/omega_contracts" not in boundary
    assert "omega_engine_governance/contracts/contract_canonical_definitions/math" in boundary
    assert "archive_crates" not in gamma and 'join("tests/fixtures/conformance")' in gamma
    assert (ROOT / "omega_engine_governance/contracts/contract_canonical_definitions/math/functional_layer_boundary.contract.yaml").is_file()
