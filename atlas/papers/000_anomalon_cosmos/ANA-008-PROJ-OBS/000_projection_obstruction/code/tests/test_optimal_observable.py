"""Exact checks for the optimal coefficient, the XX path, and K_{2,3}."""

from fractions import Fraction

import sympy as sp

import optimal_observable as model
import short_time_jets as jets
import signed_cut_purity as rings


def test_partial_trace_of_one_site_pauli_is_four_times_that_pauli():
    zero = sp.zeros(2)
    for site in range(3):
        factors = [jets.I2, jets.I2, jets.I2]
        factors[site] = jets.Z
        local = jets.tensor(*factors)
        for kept in range(3):
            marginal = jets.partial_trace(local, (2, 2, 2), (kept,))
            expected = 4 * jets.Z if kept == site else zero
            assert marginal == expected


def test_saturation_identity_is_the_antiderivative():
    a, t, tau = sp.symbols("a t tau", positive=True)
    sine_integral = sp.integrate(a * sp.sin(a * tau), (tau, 0, t))
    assert sp.simplify(sine_integral - (1 - sp.cos(a * t))) == 0
    # J>0 makes the rate a=2|J|. The absolute integrand equals this antiderivative
    # only while 2|J|t stays inside [0, π/2].
    j = sp.symbols("J", positive=True)
    rate = 2 * j
    signed = sp.integrate(rate * sp.sin(rate * tau), (tau, 0, t))
    assert sp.simplify(signed - (1 - sp.cos(rate * t))) == 0
    absolute = sp.integrate(rate * sp.Abs(sp.sin(rate * tau)), (tau, 0, t))
    for elapsed in (sp.pi / 8, sp.pi / 4):
        got = sp.simplify(absolute.subs({j: 1, t: elapsed}))
        exact = sp.simplify(1 - sp.cos(rate.subs(j, 1) * elapsed))
        assert got == exact
    assert sp.simplify(absolute.subs({j: 1, t: sp.pi})) == 4
    assert sp.simplify(1 - sp.cos(2 * sp.pi)) == 0


def test_yx_witness_meets_the_operator_norm():
    gap = model.yx_coefficient_gap()
    assert gap["partial_left"] == sp.zeros(2)
    assert gap["partial_right"] == sp.zeros(2)
    assert gap["trace_norm"] == 4
    assert gap["upper"] == gap["lower"] == 1


def test_section_61_coefficient_is_the_sine():
    phi = sp.symbols("phi", real=True)
    evolved = model.section_61_evolution(phi)
    yx = jets.tensor(jets.Y, jets.X)
    coefficient = sp.simplify(sp.trace(evolved * yx) / 4)
    assert sp.simplify(coefficient - sp.sin(2 * phi)) == 0
    witness = yx / model.trace_norm(yx)
    assert sp.simplify(sp.trace(evolved * witness) - coefficient) == 0
    remainder = sp.simplify(evolved - model.local_projection(evolved))
    upper = sp.simplify(model.operator_norm(remainder))
    assert sp.simplify(upper - sp.Abs(coefficient)) == 0


def test_two_edge_path_coefficient_equals_the_error_and_beats_the_norm_sum():
    result = model.xx_path_comparison()
    j, t = sp.symbols("J t", real=True)
    assert result["bonds_commute"] == sp.zeros(8)
    assert result["z1_commutes_with_far_bond"] == sp.zeros(8)
    assert result["marginals"] == [sp.zeros(2), sp.zeros(2), sp.zeros(2)]
    assert result["leakage"] == [2 * sp.Abs(j), 2 * sp.Abs(j)]
    assert sp.simplify(result["expectation"] - sp.cos(2 * j * t)) == 0
    assert sp.simplify(result["error"] - (1 - sp.cos(2 * j * t))) == 0
    yx = jets.tensor(jets.Y, jets.X)
    coefficient = sp.simplify(sp.trace(result["near_reduced"] * yx) / 4)
    assert sp.simplify(coefficient - sp.sin(2 * j * t)) == 0
    upper, lower = result["near"]
    assert sp.simplify(upper - sp.Abs(coefficient)) == 0
    assert sp.simplify(lower * upper - coefficient**2) == 0
    assert result["far_remainder"] == sp.zeros(4)
    assert result["far"] == (0, 0)
    series = result["error"].series(t, 0, 3).removeO()
    assert series.coeff(t, 1) == 0
    assert sp.simplify(series.coeff(t, 2) - 2 * j**2) == 0
    jp, tp, tau = sp.symbols("Jp Tp tau", positive=True)
    absolute = sp.integrate(2 * jp * sp.Abs(sp.sin(2 * jp * tau)), (tau, 0, tp))
    on_window = sp.simplify(absolute.replace(sp.Min, lambda left, _right: left))
    window_error = sp.simplify(result["error"].subs({j: jp, t: tp}))
    assert sp.simplify(on_window - window_error) == 0
    exterior_error = sp.simplify(result["error"].subs({j: 1, t: sp.pi}))
    exterior_integral = sp.simplify(absolute.subs({jp: 1, tp: sp.pi}))
    assert exterior_error == 0
    assert exterior_integral == 4
    endpoint_error = sp.simplify(result["error"].subs({j: 1, t: sp.pi / 4}))
    endpoint_crude = sp.simplify(sum(result["leakage"]).subs(j, 1) * (sp.pi / 4))
    assert endpoint_crude == sp.pi
    assert endpoint_crude > endpoint_error


def test_k23_preparations_match_isolated_squares_and_separate_four_classes():
    positive = rings.ring_purity_at_pi_over_8(4)
    negative = rings.ring_purity_at_pi_over_8(4, (0,))
    rows = model.k23_table()
    signs = {"++": (1, 1), "+-": (1, -1), "-+": (-1, 1), "--": (-1, -1)}
    for name, (first, second) in signs.items():
        assert model.as_fraction(rows[name]["first_square"]) == (positive if first == 1 else negative)
        assert model.as_fraction(rows[name]["second_square"]) == (positive if second == 1 else negative)
        third = positive if first * second == 1 else negative
        assert model.as_fraction(rows[name]["third_square"]) == third
    assert model.as_fraction(rows["++"]["all_active"]) == Fraction(7, 16)
    others = [model.as_fraction(rows[name]["all_active"]) for name in ("+-", "-+", "--")]
    assert others == [Fraction(5, 16), Fraction(5, 16), Fraction(5, 16)]
    assert len({rows[name]["all_active"] for name in ("+-", "-+", "--")}) == 1
