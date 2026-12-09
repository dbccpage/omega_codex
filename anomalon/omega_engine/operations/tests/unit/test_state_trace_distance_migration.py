"""Independent rational state fixtures and explicit projection/migration custody."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess

from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document

ROOT = Path(__file__).resolve().parents[5]
MIGRATION = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/state_trace_distance_migration_001/migration.json"
BINDINGS = ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def blob(source, path):
    return subprocess.check_output(["git", "cat-file", "blob", source + ":" + path], cwd=ROOT)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def rational(pair):
    assert type(pair) is list and len(pair) == 2
    numerator, denominator = pair
    assert type(numerator) is type(denominator) is int and denominator > 0
    return Fraction(numerator, denominator)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def mul(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def conj(a):
    return a[0], -a[1]


def test_historical_identity_and_doctrine_change_only_by_declared_spectral_dependencies():
    migration = read()
    math = migration["mathematical_declaration"]
    raw = (ROOT / math["source"]).read_bytes()
    historical = blob(math["historical_source_commit"], math["source"])
    assert sha(historical) == math["historical_sha256"]
    anchor = b"    contracts: []\n"
    applied = b"    contracts:\n" + b"".join(b"    - " + urn.encode() + b"\n" for urn in math["compatible_dependency_additions"])
    assert historical.count(anchor) == 1 and raw == historical.replace(anchor, applied)
    assert sha(raw) == math["sha256"] and raw == (ROOT / math["projection"]).read_bytes()
    assert subprocess.check_output(["git", "rev-parse", math["historical_source_commit"] + ":" + math["source"]], cwd=ROOT).decode().strip() == math["historical_blob"]
    doc = _document(raw, math["source"])
    assert doc["contract_id"] == "urn:omega:math:distinguishability_functional:v1.0.0"
    assert doc["descriptor"]["evidence_ceiling"] == "ShapeOnly"
    assert doc["descriptor"]["authority_effect"] == "none" and doc["descriptor"]["runtime_enforcement"] is False
    manifest = json.loads((ROOT / "omega_engine_governance/contracts/documentation/omega_contracts.v1.json").read_bytes())
    entries = [e for e in manifest["entries"] if e["projection"] == math["projection"]]
    assert len(entries) == 1 and entries[0]["source"] == math["source"]
    assert entries[0]["review"]["decision"] == "GOVERNANCE_ADDS_DEPENDENCIES"
    assert entries[0]["review"]["baseline_commit"] == migration["source_commit_before_changes"]
    assert sha(blob(migration["source_commit_before_changes"], math["projection"])) == entries[0]["review"]["previous_projection_sha256"]


def test_every_fixture_has_an_independent_exact_diagonal_or_complex_polynomial_oracle():
    fixture = read()["fixture"]
    raw = (ROOT / fixture["path"]).read_bytes()
    assert sha(raw) == fixture["sha256"]
    data = json.loads(raw)
    assert data["schema"] == "omega.state-trace-distance.fixtures.v1"
    assert data["authority_effect"] == "None"
    assert len(data["diagonal_cases"]) == fixture["diagonal_cases"] == 5
    assert len(data["pure_cases"]) == fixture["pure_cases"] == 2
    names = set()
    for case in data["diagonal_cases"]:
        assert case["name"] not in names
        names.add(case["name"])
        left, right, levels = [list(map(rational, case[key])) for key in ("left", "right", "eigenvalues")]
        assert len(left) == len(right) == len(levels) > 0
        assert all(x >= 0 for x in left + right) and sum(left) == sum(right) == 1
        difference = sorted(a-b for a, b in zip(left, right))
        assert levels == difference
        assert rational(case["distance"]) == sum(map(abs, difference)) / 2
    for case in data["pure_cases"]:
        assert case["name"] not in names
        names.add(case["name"])
        left = [tuple(map(rational, value)) for value in case["left"]]
        right = [tuple(map(rational, value)) for value in case["right"]]
        assert len(left) == len(right) == 2
        for vector in (left, right):
            assert sum(x*x+y*y for x, y in vector) == 1
        difference = [[sub(mul(left[i], conj(left[j])), mul(right[i], conj(right[j]))) for j in range(2)] for i in range(2)]
        assert all(difference[i][j] == conj(difference[j][i]) for i in range(2) for j in range(2))
        trace = add(difference[0][0], difference[1][1])
        determinant = sub(mul(difference[0][0], difference[1][1]), mul(difference[0][1], difference[1][0]))
        levels = list(map(rational, case["eigenvalues"]))
        assert len(levels) == 2 and levels == sorted(levels)
        assert trace == (sum(levels), 0)
        assert determinant == (levels[0]*levels[1], 0)
        assert rational(case["distance"]) == (abs(levels[0])+abs(levels[1]))/2
    assert len(names) == 7
    # The separate native near-density witness is deliberately NOT exact PSD.
    delta = Fraction(1, 2**30)
    assert 0 < delta < Fraction(1, 10**8)
    left, right = [1+delta, -delta], [-delta, 1+delta]
    assert sum(left) == sum(right) == 1
    assert sum(abs(a-b) for a, b in zip(left, right))/2 == 1+2*delta > 1
    # Independent exact arithmetic for the extracted accumulator witness,
    # not a claim that these values constitute admitted density inputs.
    small_half = Fraction(1, 2**54)
    exact_total = 1 + 3*small_half
    assert float(exact_total) == 1.0 + 2.0**-52
    sequential = 1.0
    for _ in range(3):
        sequential += float(small_half)
    assert sequential == 1.0


def test_runtime_binding_names_every_witness_and_keeps_approximation_explicit():
    migration = read()
    rows = [r for r in json.loads(BINDINGS.read_bytes()) if r["source"] == migration["source"]]
    assert len(rows) == 1
    row = rows[0]
    source, raw = (ROOT / row["source"]).read_bytes(), (ROOT / row["document"]).read_bytes()
    assert sha(source) == row["source_sha256"] and sha(raw) == row["document_sha256"]
    doc = _document(raw, row["document"])
    assert doc["contract_id"] == row["contract_id"] and row["document"] == migration["file_contract"]
    assert doc["file"] == row["declared_file"] and doc["crate"] == row["owner"]
    assert doc["runtime_enforcement"] is True
    assert doc["authority_effect"] == "none" and doc["customer_claim_allowed"] is False
    assert doc["exactness"]["approximate_modes_allowed"] is True
    assert "exact_positive_semidefinite_or_physical_state_certificate" in doc["does_not_own"]
    declared = [node.rsplit("::", 1)[-1] for node in doc["required_tests"]]
    actual = [name.decode() for name in re.findall(rb"#\[test\]\s*fn\s+(\w+)\s*\(", source)]
    assert sorted(declared) == sorted(actual) and len(actual) == len(set(actual)) == 23
    assert migration["fixture"]["native_test"] in doc["required_tests"]
    assert source.count(b"~~~compile_fail") == 3
    assert all(text.encode() in source for text in doc["required_substrings"])


def test_legacy_general_matrix_path_and_schatten_apis_remain_explicitly_unmigrated():
    migration = read()
    baseline = migration["source_commit_before_changes"]
    assert migration["authority_effect"] == "None" and migration["open_obligations"]
    legacy = migration["legacy"]
    assert legacy["disposition"] == "RETAIN_PENDING_OWNED_API_AND_CALLER_MIGRATION"
    for row in legacy["paths"]:
        raw = (ROOT / row["path"]).read_bytes()
        assert raw == blob(baseline, row["path"]) and sha(raw) == row["sha256"]
    for query in legacy["queries"]:
        result = subprocess.run(["git", "grep", "-l", "-z", "-F", query["literal"], baseline, "--", "*.py"], cwd=ROOT, capture_output=True, check=False)
        assert result.returncode in (0, 1)
        assert [p.decode().removeprefix(baseline + ":") for p in result.stdout.split(b"\0") if p] == query["hits"]


def test_hash_bound_distinguishability_inputs_have_explicit_windows_lf_rules():
    migration = read()
    paths = [migration["source"], migration["file_contract"], migration["fixture"]["path"], migration["mathematical_declaration"]["source"]]
    fields = subprocess.check_output(["git", "check-attr", "-z", "text", "eol", "--", *paths], cwd=ROOT).split(b"\0")
    assert [p.decode() for p in fields[:-1]] == [
        value for path in paths for attribute, expected in (("text", "set"), ("eol", "lf")) for value in (path, attribute, expected)]
