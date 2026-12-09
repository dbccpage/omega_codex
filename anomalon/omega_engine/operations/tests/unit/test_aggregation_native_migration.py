"""Independent exact graph-aggregation arithmetic and migration custody."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess

from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document

ROOT = Path(__file__).resolve().parents[5]
MIGRATION = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/aggregation_migration_001/migration.json"
BINDINGS = ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def blob(commit, path):
    return subprocess.check_output(["git", "cat-file", "blob", commit + ":" + path], cwd=ROOT)


def test_aggregation_historical_declaration_is_restored_without_new_law_or_authority():
    declaration = read()["mathematical_declaration"]
    original = blob(declaration["historical_commit"], declaration["source"])
    assert hashlib.sha256(original).hexdigest() == declaration["sha256"]
    assert subprocess.check_output(["git", "hash-object", "--stdin"], input=original, cwd=ROOT).decode().strip() == declaration["historical_blob_oid"]
    assert original == blob(read()["source_commit_before_changes"], declaration["projection"])
    assert original == (ROOT / declaration["source"]).read_bytes() == (ROOT / declaration["projection"]).read_bytes()
    document = _document(original, declaration["source"])
    assert document["descriptor"]["authority_effect"] == "none"
    assert document["descriptor"]["runtime_enforcement"] is False
    assert document["descriptor"]["evidence_ceiling"] == "ShapeOnly"


def test_independent_fraction_cases_include_a_real_increase_and_multiplicity():
    results = {}
    for case in read()["independent_cases"]:
        values, edges, partition = list(map(Fraction, case["values"])), case["edges"], case["partition"]
        labels = sorted(set(partition))
        assert labels == list(range(len(labels))) and len(values) == len(partition)
        blocks = {label: [v for v, owner in zip(values, partition) if owner == label] for label in labels}
        averages = [sum(blocks[label], Fraction(0)) / len(blocks[label]) for label in labels]
        assert averages == list(map(Fraction, case["coarse_values"]))
        fine = sum((abs(values[b] - values[a]) for a, b in edges), Fraction(0))
        coarse, collapsed, surviving = Fraction(0), [], []
        for index, (a, b) in enumerate(edges):
            if partition[a] == partition[b]:
                collapsed.append(index)
            else:
                surviving.append(index)
                coarse += abs(averages[partition[b]] - averages[partition[a]])
        assert fine == case["fine_defect"] and coarse == case["coarse_defect"]
        assert collapsed == case["collapsed"] and surviving == case["surviving"]
        comparison = "Increased" if coarse > fine else ("Decreased" if coarse < fine else "Unchanged")
        assert comparison == case["comparison"]
        results[case["name"]] = comparison
    assert results["averaging_counterexample"] == "Increased"
    assert results["disconnected_blocks"] == "Decreased"
    assert results["parallel_reverse_loop"] == "Unchanged"


def test_aggregation_source_binding_names_every_witness_and_rejects_theorem_credit():
    migration = read()
    rows = [r for r in json.loads(BINDINGS.read_bytes()) if r["source"] == migration["source"]]
    assert len(rows) == 1
    row = rows[0]
    source, raw = (ROOT / row["source"]).read_bytes(), (ROOT / row["document"]).read_bytes()
    assert hashlib.sha256(source).hexdigest() == row["source_sha256"]
    assert hashlib.sha256(raw).hexdigest() == row["document_sha256"]
    doc = _document(raw, row["document"])
    assert row["document"] == migration["file_contract"]
    assert doc["contract_id"] == row["contract_id"] and doc["file"] == row["declared_file"]
    assert doc["authority_effect"] == "none" and doc["runtime_enforcement"] is True
    assert doc["customer_claim_allowed"] is False
    assert "universal_coarse_graining_monotonicity_theorem" in doc["does_not_own"]
    declared = [node.rsplit("::", 1)[-1] for node in doc["required_tests"]]
    actual = [node.decode() for node in re.findall(rb"#\[test\]\s*fn\s+(\w+)\s*\(", source)]
    assert sorted(declared) == sorted(actual)
    assert len(declared) == len(set(declared)) == 12
    assert source.count(b"~~~compile_fail") == 2
    assert {c["native_test"] for c in migration["independent_cases"]} <= set(declared)
    for marker in doc["required_substrings"]:
        assert marker.encode() in source


def test_legacy_aggregation_and_literal_consumers_remain_explicitly_unmigrated():
    migration = read()
    old, legacy = migration["source_commit_before_changes"], migration["legacy"]
    assert legacy["disposition"] == "RETAIN_UNCHANGED_PENDING_CALLER_MIGRATION"
    assert blob(old, legacy["path"]) == (ROOT / legacy["path"]).read_bytes()
    for query, expected in ((legacy["literal_query"], legacy["literal_hits"]), (legacy["relative_query"], legacy["relative_hits"])):
        result = subprocess.run(["git", "grep", "-l", "-z", "-F", query, old, "--", "*.py"], cwd=ROOT, capture_output=True)
        assert result.returncode in (0, 1)
        assert [p.decode().split(":", 1)[1] for p in result.stdout.split(b"\0") if p] == expected
    assert legacy["findings"] and migration["open_obligations"] and migration["authority_effect"] == "None"


def test_new_hash_bound_inputs_have_explicit_checkout_byte_policy():
    paths = [
        read()["source"], read()["file_contract"], read()["mathematical_declaration"]["source"],
        "omega_engine/crates_rs/omega_functional/src/factory.rs",
        "omega_engine/crates_rs/omega_functional/src/gamma2.rs",
        "omega_engine_governance/contracts/contracts_omega_engine_crates/functional/checked_functional_factory.contract.yaml",
        "omega_engine_governance/contracts/contracts_omega_engine_crates/functional/exact_gamma2_admission.contract.yaml",
        "omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/meta_theory/functional_factory.contract.yaml",
        "anomalon/omega_engine/operations/use_cases/verification/functional_factory_vectors.py",
        "omega_engine/crates_rs/tests/omega_functional/fixtures/functional_factory_vectors.json",
    ]
    output = subprocess.check_output(["git", "check-attr", "-z", "text", "eol", "--", *paths], cwd=ROOT).split(b"\0")
    records = [tuple(p.decode() for p in output[i:i+3]) for i in range(0, len(output) - 1, 3)]
    assert records == [(path, attr, value) for path in paths for attr, value in (("text", "set"), ("eol", "lf"))]
