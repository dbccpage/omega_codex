"""Tests for partition refinement in omega_atlas_reconciliation."""

from omega_engine_py.omega_atlas_reconciliation import compute_congruence_core_quotient


def test_congruence_core_quotient_two_classes():
    # 4 states: {0, 1} obs=0, {2, 3} obs=1
    obs_map = [0, 0, 1, 1]
    actions = [lambda s: s]  # Identity
    res = compute_congruence_core_quotient(4, actions, obs_map)
    assert res.num_classes == 2
    assert len(res.equivalence_classes) == 2
