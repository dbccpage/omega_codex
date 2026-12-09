"""Independent finite spectral arithmetic and explicit migration nonclaims."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess

from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document

ROOT = Path(__file__).resolve().parents[5]
MIGRATION = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/finite_spectrum_migration_001/migration.json"
BINDINGS = ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def blob(commit, path):
    return subprocess.check_output(["git", "cat-file", "blob", commit + ":" + path], cwd=ROOT)


def test_spectrum_math_identities_remain_unchanged_shape_only_declarations():
    migration = read()
    for declaration in migration["mathematical_declarations"]:
        raw = (ROOT / declaration["source"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == declaration["sha256"]
        assert raw == blob(migration["source_commit_before_changes"], declaration["source"])
        assert raw == (ROOT / declaration["projection"]).read_bytes()
        doc = _document(raw, declaration["source"])
        assert doc["descriptor"]["authority_effect"] == "none"
        assert doc["descriptor"]["runtime_enforcement"] is False
        assert doc["descriptor"]["evidence_ceiling"] == "ShapeOnly"


def test_exact_characteristic_polynomial_and_diagonal_oracles_match_all_fixtures():
    fixture = read()["fixture"]
    raw = (ROOT / fixture["path"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == fixture["sha256"]
    data = json.loads(raw)
    assert data["schema"] == "omega.finite-hermitian-spectrum.fixtures.v1"
    assert data["authority_effect"] == "None" and len(data["cases"]) == fixture["cases"] == 6
    names = set()
    for case in data["cases"]:
        assert case["name"] not in names
        names.add(case["name"])
        matrix, levels, spacings = case["matrix"], case["eigenvalues"], case["spacings"]
        n = len(matrix)
        assert n > 0 and all(len(row) == n for row in matrix)
        assert len(levels) == n and levels == sorted(levels)
        assert all(type(x) is int for row in matrix for z in row for x in z)
        for row in range(n):
            for column in range(n):
                re_part, im_part = matrix[row][column]
                other_re, other_im = matrix[column][row]
                assert (re_part, im_part) == (other_re, -other_im)
        if all(matrix[r][c] == [0, 0] for r in range(n) for c in range(n) if r != c):
            assert list(map(Fraction, levels)) == sorted(Fraction(matrix[i][i][0]) for i in range(n))
        else:
            assert n == 2
            a, d = Fraction(matrix[0][0][0]), Fraction(matrix[1][1][0])
            x, y = map(Fraction, matrix[0][1])
            left, right = map(Fraction, levels)
            assert left + right == a + d
            assert left * right == a * d - x*x - y*y
        assert list(map(Fraction, spacings)) == [Fraction(b) - Fraction(a) for a, b in zip(levels, levels[1:])]
    assert {"complex_characteristic_polynomial", "imaginary_pauli_matrix", "degenerate_lowest_level", "singleton_no_spacing"} <= names


def test_spectrum_file_binding_matches_every_native_witness_and_keeps_approximation_explicit():
    migration = read()
    rows = [r for r in json.loads(BINDINGS.read_bytes()) if r["source"] == migration["source"]]
    assert len(rows) == 1
    row = rows[0]
    source, raw = (ROOT / row["source"]).read_bytes(), (ROOT / row["document"]).read_bytes()
    assert hashlib.sha256(source).hexdigest() == row["source_sha256"]
    assert hashlib.sha256(raw).hexdigest() == row["document_sha256"]
    doc = _document(raw, row["document"])
    assert doc["contract_id"] == row["contract_id"] and row["document"] == migration["file_contract"]
    assert doc["file"] == row["declared_file"]
    assert doc["authority_effect"] == "none" and doc["customer_claim_allowed"] is False
    assert doc["runtime_enforcement"] is True and doc["exactness"]["approximate_modes_allowed"] is True
    assert "exact_spectral_or_rounding_error_certificate" in doc["does_not_own"]
    declared = [node.rsplit("::",1)[-1] for node in doc["required_tests"]]
    actual = [s.decode() for s in re.findall(rb"#\[test\]\s*fn\s+(\w+)\s*\(", source)]
    assert sorted(declared) == sorted(actual) and len(declared) == len(set(declared)) == 15
    assert migration["fixture"]["native_test"] in doc["required_tests"]
    assert source.count(b"~~~compile_fail") == 2
    for text in doc["required_substrings"]:
        assert text.encode() in source


def test_legacy_order_diagnostic_and_transport_are_not_falsely_marked_as_spectral_ports():
    migration = read()
    old, legacy = migration["source_commit_before_changes"], migration["legacy"]
    raw = (ROOT / legacy["path"]).read_bytes()
    assert raw == blob(old, legacy["path"]) and hashlib.sha256(raw).hexdigest() == legacy["sha256"]
    assert legacy["disposition"] == "RETAIN_UNCHANGED_PENDING_OWNED_CAPABILITY_MIGRATION"
    for query in legacy["queries"]:
        result = subprocess.run(["git", "grep", "-l", "-z", "-F", query["literal"], old, "--", "*.py"], cwd=ROOT, capture_output=True)
        assert result.returncode in (0, 1)
        assert [p.decode().split(":",1)[1] for p in result.stdout.split(b"\0") if p] == query["hits"]
    assert len(legacy["findings"]) >= 3 and migration["open_obligations"]
    assert migration["authority_effect"] == "None"


def test_spectrum_source_contract_and_fixture_have_explicit_windows_byte_policy():
    migration = read()
    paths = [migration["source"], migration["file_contract"], migration["fixture"]["path"]]
    output = subprocess.check_output(["git", "check-attr", "-z", "text", "eol", "--", *paths], cwd=ROOT).split(b"\0")
    records = [tuple(p.decode() for p in output[i:i+3]) for i in range(0,len(output)-1,3)]
    assert records == [(path, attr, value) for path in paths for attr,value in (("text","set"),("eol","lf"))]
