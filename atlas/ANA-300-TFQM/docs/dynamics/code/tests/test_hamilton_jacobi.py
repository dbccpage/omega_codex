"""Exact verification tests for `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/dynamics/code`."""

from __future__ import annotations

from fractions import Fraction
import pytest

from hamilton_jacobi import (
    LayeredComparisonSystem,
    LayeredEdge,
    U0Comparison,
    all_null,
    apart,
    coarse_report_countermodel,
    crossing_branches_witness,
    free_particle_endpoint,
    null,
    solve_layered_hj,
    zero_verdict_signed_collision,
)


def test_hj_01_u0_zero_test_and_signed_collision() -> None:
    comp: U0Comparison[int, int] = U0Comparison(
        difference=lambda x, y: y - x, is_zero=lambda r: r == 0
    )
    assert null(comp, 3, 3) is True
    assert apart(comp, 3, 3) is False
    assert all_null(comp, 5, [5, 5, 5]) is True
    assert all_null(comp, 5, [5, 6, 5]) is False

    witness = zero_verdict_signed_collision()
    assert witness.verdict_pos is False
    assert witness.verdict_neg is False
    assert witness.verdict_pos == witness.verdict_neg
    assert witness.residual_pos == 1
    assert witness.residual_neg == -1
    assert witness.residual_pos != witness.residual_neg


def test_hj_02_layered_dag_best_append_and_domain_exclusion() -> None:
    system = LayeredComparisonSystem(
        num_layers=3,
        start_state="s",
        edges=(
            LayeredEdge(0, "s", "a1", Fraction(2)),
            LayeredEdge(0, "s", "a2", Fraction(5, 2)),
            LayeredEdge(1, "a1", "b1", Fraction(3)),
            LayeredEdge(1, "a2", "b1", Fraction(1)),
            LayeredEdge(1, "a1", "b2", Fraction(1)),
            LayeredEdge(2, "b1", "t", Fraction(4)),
            LayeredEdge(2, "b2", "t", Fraction(5)),
            # Unreachable edge from an isolated state `ghost`
            LayeredEdge(1, "ghost", "b_ghost", Fraction(-100)),
        ),
    )
    result = solve_layered_hj(
        system,
        query_endpoints=((3, "t"), (2, "b_ghost"), (1, "ghost")),
    )
    # Path s -> a2 -> b1 -> t has cost 5/2 + 1 + 4 = 15/2.
    # Path s -> a1 -> b2 -> t has cost 2 + 1 + 5 = 8.
    # Path s -> a1 -> b1 -> t has cost 2 + 3 + 4 = 9.
    assert result.value_at(1, "a1") == Fraction(2)
    assert result.value_at(1, "a2") == Fraction(5, 2)
    assert result.value_at(2, "b1") == Fraction(7, 2)
    assert result.value_at(2, "b2") == Fraction(3)
    assert result.value_at(3, "t") == Fraction(15, 2)
    assert result.predecessors[(3, "t")] == "b1"
    assert result.paths[(3, "t")] == ("s", "a2", "b1", "t")

    # Unreachable endpoints stay outside the value domain
    assert result.unreachable_queried == ((2, "b_ghost"), (1, "ghost"))
    with pytest.raises(KeyError, match="outside the value domain"):
        result.value_at(2, "b_ghost")


def test_hj_02_rejects_boolean_or_out_of_range_layer() -> None:
    with pytest.raises(TypeError):
        LayeredEdge(0, "s", "a", True)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        LayeredComparisonSystem(
            num_layers=1,
            start_state="s",
            edges=(LayeredEdge(1, "s", "a", Fraction(1)),),
        )


def test_hj_03_hj_04_free_particle_endpoint_pde_and_discrete_bellman() -> None:
    for m in (Fraction(1), Fraction(3, 2), Fraction(7, 4)):
        for x0 in (Fraction(-2), Fraction(0), Fraction(1, 3)):
            for t in (Fraction(2), Fraction(5, 2)):
                for x in (Fraction(-1), Fraction(3, 4), Fraction(4)):
                    ep = free_particle_endpoint(mass=m, x0=x0, t=t, x=x)
                    assert ep.hj_pde_residual == Fraction(0)
                    assert ep.partial_t + ep.grad_x ** 2 / (2 * m) == Fraction(0)

                    h = Fraction(1, 3)
                    v_star = (x - x0) / t
                    assert ep.discrete_bellman_candidate(h, v_star) == ep.action
                    assert ep.discrete_bellman_excess(h, v_star) == Fraction(0)

                    for v in (Fraction(-1), Fraction(0), Fraction(2)):
                        excess = ep.discrete_bellman_excess(h, v)
                        expected = ep.expected_discrete_excess(h, v)
                        assert excess == expected
                        assert excess >= 0
                        if v != v_star:
                            assert excess > 0

                        # O(h^2) Taylor remainder check for S(t-h, x-hv) - [S - h(S_t + S_x v)]
                        rem = ep.one_step_taylor_remainder(h, v)
                        expected_rem = (
                            m * (x - x0 - v * t) ** 2 * h ** 2 / (2 * t ** 2 * (t - h))
                        )
                        assert rem == expected_rem


def test_hj_06_coarse_report_dropped_extension_countermodel() -> None:
    cm = coarse_report_countermodel()
    assert cm.coarse_predicted_cost == Fraction(0)
    assert cm.exact_least_cost == Fraction(1)
    assert cm.coarse_predicted_cost < cm.exact_least_cost
    assert cm.legal_full_paths == (("start", "x_live", "y"),)
    assert (2, "x_dead") not in cm.refined_values


def test_hj_06_crossing_branches_non_differentiable_minimum() -> None:
    cw = crossing_branches_witness()
    assert cw.branch1_action == Fraction(1, 2)
    assert cw.branch2_action == Fraction(1, 2)
    assert cw.branch1_slope == Fraction(1)
    assert cw.branch2_slope == Fraction(-1)
    assert cw.left_envelope_slope != cw.right_envelope_slope

    # Verify envelope selection on either side of x = 0 at t = 1
    left_b1 = free_particle_endpoint(1, -1, 1, Fraction(-1, 10))
    left_b2 = free_particle_endpoint(1, 1, 1, Fraction(-1, 10))
    assert left_b1.action < left_b2.action

    right_b1 = free_particle_endpoint(1, -1, 1, Fraction(1, 10))
    right_b2 = free_particle_endpoint(1, 1, 1, Fraction(1, 10))
    assert right_b2.action < right_b1.action


def test_negative_controls_invalid_domain_parameters() -> None:
    with pytest.raises(ValueError, match="mass must be > 0"):
        free_particle_endpoint(0, 0, 1, 1)
    with pytest.raises(ValueError, match="t must be > 0"):
        free_particle_endpoint(1, 0, 0, 1)
    ep = free_particle_endpoint(1, 0, 2, 1)
    with pytest.raises(ValueError, match="must satisfy 0 < h < t"):
        ep.discrete_bellman_candidate(0, 1)
    with pytest.raises(ValueError, match="must satisfy 0 < h < t"):
        ep.discrete_bellman_candidate(2, 1)
    with pytest.raises(TypeError):
        free_particle_endpoint(True, 0, 1, 1)  # type: ignore[arg-type]

    # Zero-layer system records start value 0 and excludes any queried non-start endpoint
    empty = LayeredComparisonSystem(num_layers=0, start_state="s", edges=())
    res = solve_layered_hj(empty, query_endpoints=((0, "s"), (0, "other")))
    assert res.value_at(0, "s") == Fraction(0)
    assert res.unreachable_queried == ((0, "other"),)
