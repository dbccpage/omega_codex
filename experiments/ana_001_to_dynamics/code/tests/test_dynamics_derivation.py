"""Unit tests and negative controls for ana_001_to_dynamics (DYN-01 through DYN-08)."""

from fractions import Fraction
import sys
from pathlib import Path

import pytest

DYN_CODE_ROOT = Path(__file__).resolve().parents[1]
if str(DYN_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(DYN_CODE_ROOT))

from dynamics_derivation.balance_and_hamilton import (  # noqa: E402
    QuadraticEdgeAction,
    SymplecticPlaneFlow,
    check_discrete_momentum_balance,
    check_euler_vs_symplectic_step,
    check_free_particle_noether,
    check_graph_balance_and_repair_invariance,
    check_mass_undetermined_control,
    check_restricted_variation_counterexample,
    check_stationary_non_minimum_action_shift,
)
from dynamics_derivation.observer_pairing_and_j import (  # noqa: E402
    GaussianRational,
    ObserverPairing,
    QuarterTurnStructure,
    check_algebraic_derivation_vs_classical_flow,
    check_report_non_descent_three_four_fifths,
)
from dynamics_derivation.u0_comparison import (  # noqa: E402
    AnchoredIntegerComparison,
    SignedCompletion,
    U0Comparison,
    check_signed_residual_vs_zero_bit,
    check_vertical_displacement_horizontal_force,
)


def test_u0_comparison_and_signed_completion() -> None:
    comp = U0Comparison(difference=lambda a, b: b - a, zero_test=lambda r: r == 0)
    assert comp.null_test(5, 5)
    assert comp.apartness(5, 7)
    assert comp.all_null(5, [5, 5])
    assert not comp.all_null(5, [5, 6])

    anchored = AnchoredIntegerComparison(potential={"o": 10, "a": 13, "b": 7}, anchor="o")
    assert anchored.difference("a", "b") == -6
    assert anchored.difference("o", "a") + anchored.difference("a", "b") == anchored.difference("o", "b")

    sc1 = SignedCompletion(pos={"x": 3, "y": 1}, neg={"x": 1})
    sc2 = SignedCompletion(pos={"x": 2}, neg={"y": 0})
    assert sc1.to_signed_dict() == {"x": 2, "y": 1}
    assert sc1.add(sc1.negate()).to_signed_dict() == {}
    assert sc1.equivalent(SignedCompletion(pos={"x": 5, "y": 1}, neg={"x": 3}))
    assert not sc1.equivalent(sc2)


def test_u0_negative_controls() -> None:
    res = check_signed_residual_vs_zero_bit()
    assert res["sign_lost_by_zero_verdict"] is True
    assert res["zero_verdicts"] == (False, False)

    cov = check_vertical_displacement_horizontal_force()
    assert cov["verdicts_coincide"] is False
    assert cov["horizontal_work"] == 0

    with pytest.raises(TypeError):
        AnchoredIntegerComparison(potential={"o": True}, anchor="o")  # type: ignore[dict-item]
    with pytest.raises(ValueError):
        SignedCompletion(pos={"x": -1}, neg={})


def test_discrete_momentum_and_graph_balance() -> None:
    bal = check_discrete_momentum_balance()
    assert bal["stationary_residuals"] == (Fraction(0), Fraction(0))
    assert any(r != 0 for r in bal["perturbed_residuals"])

    graph = check_graph_balance_and_repair_invariance()
    assert graph["z_1"] == (Fraction(2), Fraction(2), Fraction(0))
    assert graph["circulation_before"] == graph["circulation_after"] == Fraction(5)


def test_dyn07_counterexamples() -> None:
    shift = check_stationary_non_minimum_action_shift()
    assert shift["first_variation"] == 0
    assert shift["shift_at_s_1"] == 2

    restricted = check_restricted_variation_counterexample()
    assert restricted["restricted_dot"] == 0
    assert restricted["unrestricted_dot"] != 0

    mass = check_mass_undetermined_control()
    assert len(set(mass["distinct_momenta"])) == 3

    action = QuadraticEdgeAction.from_rationals([1, 1])
    with pytest.raises(ValueError):
        action.first_variation([0, 0, 0], [1, 0, 0])


def test_symplectic_flow_and_noether() -> None:
    symp = check_euler_vs_symplectic_step()
    assert symp["triangle_area"] == Fraction(27, 5)
    assert symp["h_cayley"] == symp["h0"]
    assert symp["h_euler"] == 2 * symp["h0"]
    assert symp["dissipative_divergence"] == -1

    noether = check_free_particle_noether()
    assert noether["phi_then_translate"] == noether["translate_then_phi"] == (Fraction(83, 20), Fraction(13, 20))

    non_skew = SymplecticPlaneFlow.from_matrix(1, 0, 0, 1)
    assert not non_skew.is_area_preserving()
    assert non_skew.local_quadratic_hamiltonian(Fraction(1), Fraction(1)) is None


def test_observer_pairing_quarter_turn_and_algebraic_derivation() -> None:
    # Observer with non-trivial kernel: L([x, y, z]) = [x - y, z].
    pairing = ObserverPairing.from_rows([[1, -1, 0], [0, 0, 1]])
    assert pairing.is_in_radical([3, 3, 0])
    assert not pairing.is_in_radical([1, 0, 0])
    assert pairing.pairing([2, 0, 1], [1, 1, 3]) == 3

    qt = QuarterTurnStructure.standard_planar()
    basis = [(1, 0), (0, 1), (3, -4)]
    assert qt.verify_quarter_turn_laws(basis)
    z = GaussianRational.of(3, 4)
    w = GaussianRational.of(1, -2)
    assert qt.act_qi(z * w, (1, 0)) == qt.act_qi(z, qt.act_qi(w, (1, 0)))

    # Hermitian compatibility check: h(x, y) = g(x, y) + i g(Jx, y).
    h_xy = qt.hermitian_pairing((1, 2), (3, 4))
    h_yx = qt.hermitian_pairing((3, 4), (1, 2))
    assert h_xy == h_yx.conj()

    # Negative control: anisotropic pairing violates g(Jx, y) = -g(x, Jy).
    bad_pairing = ObserverPairing.from_rows([[2, 0], [0, 1]])
    bad_qt = QuarterTurnStructure.standard_planar(pairing=bad_pairing)
    assert not bad_qt.verify_quarter_turn_laws([(1, 0), (0, 1)])

    alg = check_algebraic_derivation_vs_classical_flow()
    assert alg["leibniz_holds"] is True
    assert alg["adjoint_holds"] is True
    assert alg["distinct_from_classical_flow"] is True

    nd = check_report_non_descent_three_four_fifths()
    assert nd["initial_weights"] == (Fraction(9, 25), Fraction(16, 25))
    assert nd["post_weights_plus"] == (Fraction(1), Fraction(0))
    assert nd["post_weights_minus"] == (Fraction(49, 625), Fraction(576, 625))


def test_gaussian_rational_strict_constructor_and_type_boundaries() -> None:
    # Int normalization to Fraction works directly in constructor and .of()
    g = GaussianRational(3, -4)
    assert g.re == Fraction(3) and isinstance(g.re, Fraction)
    assert g.im == Fraction(-4) and isinstance(g.im, Fraction)

    # Reject bool and float directly in dataclass constructor
    for bad in (True, False, 1.5, "1"):
        with pytest.raises(TypeError):
            GaussianRational(bad, 0)  # type: ignore[arg-type]
        with pytest.raises(TypeError):
            GaussianRational(0, bad)  # type: ignore[arg-type]

    # Unsupported operand types return NotImplemented -> TypeError for +, -, *, /
    class FakeField:
        re = Fraction(1)
        im = Fraction(0)

        def norm_sq(self) -> Fraction:
            return Fraction(1)

        def conj(self) -> "FakeField":
            return self

    fake = FakeField()
    with pytest.raises(TypeError):
        _ = g + fake  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g - fake  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g * fake  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g / fake  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g + 1  # type: ignore[operator]


def test_free_particle_noether_accepts_non_default_rationals() -> None:
    res = check_free_particle_noether(
        q0=Fraction(1, 3),
        p0=Fraction(2, 5),
        shift_a=Fraction(7, 4),
        dt=Fraction(3),
    )
    expected_q = Fraction(1, 3) + Fraction(7, 4) + Fraction(3) * Fraction(2, 5)
    assert res["phi_then_translate"] == (expected_q, Fraction(2, 5))
    assert res["translate_then_phi"] == (expected_q, Fraction(2, 5))
    assert res["conserved_momentum"] == Fraction(2, 5)
