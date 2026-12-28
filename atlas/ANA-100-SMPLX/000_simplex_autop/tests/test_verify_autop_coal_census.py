"""The coal census is complete and the pass-rate comparison is exact."""

from pathlib import Path

from omega_simplex_autop.scripts import verify_autop_examples as verifier

FIELDS = {
    "vertices": "morphism_graph_vertices",
    "edges": "morphism_graph_edges",
    "connected_components_h0": "h0_components_count",
    "first_betti_number_beta1": "beta_1_morphism_cycles",
    "first_homology_h1": "h1_homology",
    "second_cohomology_h2": "h2_missing_proofs",
}
FULL = (
    "specifications_estate:\n  total_textbook_specifications: 97\n"
    "  expected_parse_pass_rate: 100.0\n  verdict_distribution:\n"
    "    diamond_count: 88\n    coal_count: 9\n"
)


def _item(name: str) -> dict:
    expected = verifier.EXPECTED_COAL_INVARIANTS[name]
    return {
        "file": f"textbook/{name}",
        "cohomology": {"verdict": "Coal", **{FIELDS[k]: expected[k] for k in FIELDS}},
    }


def _report(names) -> dict:
    return {
        "passed": [_item(name) for name in names],
        "total_files": 97,
        "passed_count": 97,
        "pass_rate": 100.0,
        "diamond_count": 88,
        "coal_count": 9,
    }


def _contract(tmp_path: Path, body: str) -> Path:
    path = tmp_path / "contract.yaml"
    path.write_text(body, encoding="utf-8")
    return path


def test_expected_census_has_nine_names() -> None:
    assert len(verifier.EXPECTED_COAL_INVARIANTS) == 9


def test_full_census_has_no_errors() -> None:
    assert verifier.check_coal_invariants(_report(sorted(verifier.EXPECTED_COAL_INVARIANTS))) == []


def test_missing_coal_name_fails_the_census() -> None:
    names = sorted(verifier.EXPECTED_COAL_INVARIANTS)
    assert verifier.check_coal_invariants(_report(names[1:])) == [
        f"missing coal specification: {names[0]}"
    ]


def test_duplicate_coal_name_is_refused() -> None:
    names = sorted(verifier.EXPECTED_COAL_INVARIANTS)
    assert verifier.check_coal_invariants(_report([*names, names[0]])) == [
        f"duplicate coal specification: {names[0]}"
    ]


def test_unexpected_coal_name_is_refused() -> None:
    names = sorted(verifier.EXPECTED_COAL_INVARIANTS)
    report = _report(names)
    report["passed"].append({"file": "textbook/unexpected.atp", "cohomology": {"verdict": "Coal"}})
    assert verifier.check_coal_invariants(report) == [
        "unexpected coal specification: unexpected.atp"
    ]


def test_incorrect_coal_invariant_is_refused() -> None:
    names = sorted(verifier.EXPECTED_COAL_INVARIANTS)
    report = _report(names)
    expected = verifier.EXPECTED_COAL_INVARIANTS[names[0]]["first_homology_h1"]
    report["passed"][0]["cohomology"]["h1_homology"] = -1
    assert verifier.check_coal_invariants(report) == [
        f"{names[0]}: h1_homology -1 != {expected}"
    ]


def test_malformed_cohomology_is_refused() -> None:
    names = sorted(verifier.EXPECTED_COAL_INVARIANTS)
    report = _report(names)
    report["passed"][0]["cohomology"] = "invalid"
    assert verifier.check_coal_invariants(report) == [
        f"{names[0]}: invalid cohomology analysis in report"
    ]


def test_contract_without_a_key_names_the_key(tmp_path: Path) -> None:
    body = FULL.replace("  total_textbook_specifications: 97\n", "")
    assert verifier.verify_yaml_contract(_contract(tmp_path, body), _report([])) == [
        "Contract key missing: specifications_estate.total_textbook_specifications"
    ]


def test_pass_rate_is_compared_exactly(tmp_path: Path) -> None:
    report = _report([]) | {"passed_count": 96, "pass_rate": 100.0}
    assert verifier.verify_yaml_contract(_contract(tmp_path, FULL), report) == [
        "Contract mismatch: pass rate 96/97 != 100.0%"
    ]


def test_invalid_pass_rate_is_refused(tmp_path: Path) -> None:
    body = FULL.replace("expected_parse_pass_rate: 100.0", "expected_parse_pass_rate: nope")
    assert verifier.verify_yaml_contract(_contract(tmp_path, body), _report([])) == [
        "Contract value invalid: specifications_estate.expected_parse_pass_rate"
    ]


def test_zero_total_is_not_a_valid_pass_rate(tmp_path: Path) -> None:
    body = FULL.replace("total_textbook_specifications: 97", "total_textbook_specifications: 0")
    report = _report([]) | {"total_files": 0, "passed_count": 0}
    assert verifier.verify_yaml_contract(_contract(tmp_path, body), report) == [
        "Report value invalid: pass counts"
    ]
