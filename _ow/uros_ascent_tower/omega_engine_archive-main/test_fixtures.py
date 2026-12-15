from omega_epk.fixtures import (
    exact_composition_fixture,
    poe_moe_reference_table_fixture,
)


def test_exact_composition_fixture_additive_costs_and_orientation():
    segments_a_to_b, segments_b_to_c, composed_paths, boundary_ids = (
        exact_composition_fixture()
    )

    assert segments_a_to_b
    assert segments_b_to_c
    assert boundary_ids == {"S_b1", "S_b2"}

    for path in composed_paths:
        assert path.composed_cost == path.first.cost + path.second.cost
        assert path.first.target.id in boundary_ids
        assert path.second.source.id in boundary_ids


def test_poe_moe_reference_table_fixture_labeled_reference():
    ref = poe_moe_reference_table_fixture()
    assert ref["source"] == "paper_reference_table"
    assert ref["evidence_class"] == "ReferenceTable"
    assert "moe" in ref
    assert "poe" in ref
