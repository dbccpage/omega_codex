"""End-to-end tests, negative controls, and Rust cross-reference checks for stages S0-S5."""

from fractions import Fraction
import math
from pathlib import Path
import sys

import numpy as np
import pytest

EVE_CODE_ROOT = Path(__file__).resolve().parents[1]
if str(EVE_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(EVE_CODE_ROOT))

from everettian_derivation import (  # noqa: E402
    CROSS_REFERENCES,
    GaussianRational,
    QSqrt2,
    QSqrt5,
    apply_matrix_qi,
    rational_root_candidates_5x2_5x_1,
    run_derivation_chain,
    stage_s0_bare_mark,
    stage_s1_comparison_and_signed_completion,
    stage_s2_observer_pairing_and_j,
    stage_s3_phase_blind_weights,
    stage_s4_double_slit_records,
    stage_s5_everett_and_worlds,
    verify_cross_references,
)


def test_cross_references_exist_on_disk_with_symbols() -> None:
    stats = verify_cross_references()
    assert stats["stages"] == 6
    assert stats["files"] >= 28
    assert stats["symbols"] >= 60
    for stage_id in ("S0", "S1", "S2", "S3", "S4", "S5"):
        assert stage_id in CROSS_REFERENCES
        assert len(CROSS_REFERENCES[stage_id]) >= 2


def test_full_derivation_chain_s0_to_s5() -> None:
    chain = run_derivation_chain()
    assert list(chain.keys()) == ["S0", "S1", "S2", "S3", "S4", "S5"]

    s0 = chain["S0"]
    assert s0.witnesses["bare_mark_bytes"] == b"<>"
    assert s0.witnesses["cross_summand_map_supplied"] is False

    s1 = chain["S1"]
    assert s1.witnesses["cocycle_holds"] is True
    assert s1.witnesses["signed_reduced"] == {"e0": 1, "e1": 1}

    s2 = chain["S2"]
    assert s2.witnesses["radical_witness_in_ker_L"] is True
    assert s2.witnesses["algebraic_derivation"]["distinct_from_classical_flow"] is True

    s3 = chain["S3"]
    assert s3.witnesses["sorkin_i3"] == 0
    assert s3.witnesses["dim_deficits"] == {2: 1, 3: 2, 4: 3}

    s4 = chain["S4"]
    assert s4.witnesses["exact_p_direct"] == s4.witnesses["exact_p_formula"]
    assert s4.witnesses["three_step_coherences"] == [
        Fraction(3, 10),
        Fraction(9, 50),
        Fraction(27, 250),
    ]

    s5 = chain["S5"]
    assert s5.witnesses["bell_non_canonical_match"] is True
    assert s5.witnesses["pred_invariant_under_W"] is True


def test_negative_controls_for_every_stage_boundary() -> None:
    # 1. Non-monomial mixing fails weight descent:
    h_unnorm = (
        (GaussianRational.of(1), GaussianRational.of(1)),
        (GaussianRational.of(1), GaussianRational.of(-1)),
    )
    c_plus = (GaussianRational.of(1), GaussianRational.of(1))
    c_minus = (GaussianRational.of(1), GaussianRational.of(-1))
    assert tuple(x.norm_sq() for x in c_plus) == tuple(x.norm_sq() for x in c_minus)
    out_plus = tuple(x.norm_sq() for x in apply_matrix_qi(h_unnorm, c_plus))
    out_minus = tuple(x.norm_sq() for x in apply_matrix_qi(h_unnorm, c_minus))
    assert out_plus != out_minus

    # 2. Equal overlap (|gamma| = 1) with unequal weights (9/10, 1/10) breaks V = |gamma|:
    w1, w2, gamma = Fraction(9, 10), Fraction(1, 10), Fraction(1)
    pmax = Fraction((3 + 1) ** 2, 20)
    pmin = Fraction((3 - 1) ** 2, 20)
    vis = (pmax - pmin) / (pmax + pmin)
    assert vis == Fraction(3, 5)
    assert vis != gamma
    assert math.isclose(float(vis), 2 * math.sqrt(float(w1 * w2)) * float(gamma))

    # 3. Discarding records fails coherent reversal:
    ready = np.zeros(8)
    ready[0] = 1.0
    initial = np.kron(np.array([0.6, 0.8j]), ready)
    perm = [s * 8 + (e ^ 7 if s else e) for s in range(2) for e in range(8)]
    recorded = initial[perm]
    rho_rec = recorded.reshape(2, 8) @ recorded.reshape(2, 8).conj().T
    reset = np.kron(rho_rec, np.outer(ready, ready))
    after_inv = reset[np.ix_(perm, perm)]
    rho_after = np.trace(after_inv.reshape(2, 8, 2, 8), axis1=1, axis2=3)
    assert abs(rho_after[0, 1]) < 1e-12
    assert abs((initial.reshape(2, 8) @ initial.reshape(2, 8).conj().T)[0, 1]) > 0.4

    # 4. Irrational (5 +- sqrt(5))/10 fails finite equal-weight rational counting:
    w_irrat = QSqrt5.of(Fraction(1, 2), Fraction(1, 10))
    assert not w_irrat.is_rational()
    assert QSqrt5.of(5) * w_irrat * w_irrat - QSqrt5.of(5) * w_irrat + QSqrt5.of(1) == QSqrt5.of(0)
    for _, poly_val in rational_root_candidates_5x2_5x_1():
        assert poly_val != 0
    w_float = w_irrat.to_float()
    assert all(abs(Fraction(m, n) - w_float) > 1e-6 for n in range(1, 50) for m in range(0, n + 1))

    # 5. Q(sqrt(2)) Galois conjugate yields a distinct normalized positive measure:
    a = QSqrt2.of(Fraction(-3, 17), Fraction(-8, 17))
    c = QSqrt2.of(Fraction(12, 17), Fraction(-2, 17))
    a2, c2 = a * a, c * c
    assert a2 + c2 == QSqrt2.of(1)
    assert a2.galois_conjugate() + c2.galois_conjugate() == QSqrt2.of(1)
    assert a2 != a2.galois_conjugate()

    # 6. Individual stage calls remain independently valid and expose non-empty Terms:
    for fn in (
        stage_s0_bare_mark,
        stage_s1_comparison_and_signed_completion,
        stage_s2_observer_pairing_and_j,
        stage_s3_phase_blind_weights,
        stage_s4_double_slit_records,
        stage_s5_everett_and_worlds,
    ):
        receipt = fn()
        assert receipt.terms.holds_on
        assert receipt.terms.refused_conflations


def test_exact_fields_strict_constructors_and_cross_field_rejection() -> None:
    # Direct dataclass construction normalizes ints to Fractions
    q2 = QSqrt2(1, -2)
    q5 = QSqrt5(3, 1)
    assert q2.a == Fraction(1) and isinstance(q2.a, Fraction)
    assert q5.b == Fraction(1) and isinstance(q5.b, Fraction)
    assert (q2 / QSqrt2.of(2, 1)) * QSqrt2.of(2, 1) == q2
    assert (q5 / QSqrt5.of(2, 1)) * QSqrt5.of(2, 1) == q5

    # Reject bool, float, and non-exact inputs directly in dataclass constructors
    for cls in (QSqrt2, QSqrt5, GaussianRational):
        for bad in (True, False, 0.5, 1.0, "2"):
            with pytest.raises(TypeError):
                cls(bad, 0)  # type: ignore[arg-type]
            with pytest.raises(TypeError):
                cls(0, bad)  # type: ignore[arg-type]

    # Cross-field arithmetic raises TypeError instead of duck-typing .a/.b or .re/.im
    g = GaussianRational.of(1, 2)
    with pytest.raises(TypeError):
        _ = q2 + q5  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q2 - q5  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q2 * q5  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q2 / q5  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q5 + q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q5 - q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q5 * q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q5 / q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g + q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g - q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g * q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g / q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q2 + g  # type: ignore[operator]
