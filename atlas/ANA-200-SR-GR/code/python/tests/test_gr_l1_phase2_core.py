"""Soviet Builder Phase 2 Core Suite for gr_l1 Slice A modules.

Covers:
1. Class 1 (Hypothesis): exact-rational gauge invariance, strong duality, and dual
   feasibility over Fraction without scipy/numpy.
2. Class 2 (Negative Controls): bool/ragged/shape refusals in exact_lp and
   dual_certificate; read-only array & mapping immutability; non-hex & tampered
   TransitionCert rejection.
3. Class 2 (Exact-Type VO Equality & Hashability): subclass rejection and hash()
   support across all Phase 2 value objects.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from gr_l1.application.pipelines.certified import (
    FingerprintedBag,
    Pipeline,
    Step,
    Tag,
    TransitionCert,
)
from gr_l1.domain.cochain.dual_certificate import (
    DivergenceFreeDual,
    PhiCertificate,
    verify_exact_dual_witness,
)
from gr_l1.domain.cochain.l1_seminorm import EdgeCochain
from gr_l1.domain.solvers.exact_lp import (
    ExactL1Result,
    exact_rational_l1_quotient,
    solve_exact_l1_quotient_checked,
)

TRIANGLE_D0 = (
    (Fraction(-1), Fraction(1), Fraction(0)),
    (Fraction(0), Fraction(-1), Fraction(1)),
    (Fraction(1), Fraction(0), Fraction(-1)),
)

DIAMOND_D0 = (
    (Fraction(-1), Fraction(1), Fraction(0), Fraction(0)),
    (Fraction(0), Fraction(-1), Fraction(1), Fraction(0)),
    (Fraction(0), Fraction(0), Fraction(-1), Fraction(1)),
    (Fraction(1), Fraction(0), Fraction(0), Fraction(-1)),
    (Fraction(-1), Fraction(0), Fraction(1), Fraction(0)),
)


@given(
    omega=st.lists(st.integers(min_value=-40, max_value=40), min_size=3, max_size=3),
    alpha=st.lists(st.integers(min_value=-40, max_value=40), min_size=3, max_size=3),
)
@settings(max_examples=40, deadline=None)
def test_exact_lp_gauge_invariance_and_strong_duality_triangle(
    omega: list[int],
    alpha: list[int],
) -> None:
    omega_q = [Fraction(x) for x in omega]
    shift = [sum(row[j] * Fraction(alpha[j]) for j in range(3)) for row in TRIANGLE_D0]
    shifted_q = [w + s for w, s in zip(omega_q, shift, strict=True)]

    base = exact_rational_l1_quotient(omega_q, TRIANGLE_D0)
    shifted = exact_rational_l1_quotient(shifted_q, TRIANGLE_D0)

    assert base.is_certified is True
    assert base.duality_gap == Fraction(0)
    assert shifted.is_certified is True
    assert shifted.duality_gap == Fraction(0)
    assert shifted.primal_obj == base.primal_obj
    assert verify_exact_dual_witness(TRIANGLE_D0, shifted.dual_witness).is_ok()


@given(
    omega=st.lists(st.integers(min_value=-25, max_value=25), min_size=5, max_size=5),
    alpha=st.lists(st.integers(min_value=-25, max_value=25), min_size=4, max_size=4),
)
@settings(max_examples=30, deadline=None)
def test_exact_lp_gauge_invariance_and_strong_duality_diamond(
    omega: list[int],
    alpha: list[int],
) -> None:
    omega_q = [Fraction(x) for x in omega]
    shift = [sum(row[j] * Fraction(alpha[j]) for j in range(4)) for row in DIAMOND_D0]
    shifted_q = [w + s for w, s in zip(omega_q, shift, strict=True)]

    base = exact_rational_l1_quotient(omega_q, DIAMOND_D0)
    shifted = exact_rational_l1_quotient(shifted_q, DIAMOND_D0)

    assert base.is_certified is True
    assert base.duality_gap == Fraction(0)
    assert shifted.primal_obj == base.primal_obj
    assert verify_exact_dual_witness(DIAMOND_D0, base.dual_witness).is_ok()


def test_exact_lp_checked_refusals_negative_controls() -> None:
    bool_res = solve_exact_l1_quotient_checked([True, False, True], TRIANGLE_D0)
    assert bool_res.is_err() and bool_res.is_refusal()

    ragged_res = solve_exact_l1_quotient_checked(
        [1, 2],
        [[1, 0], [0]],
    )
    assert ragged_res.is_err() and ragged_res.is_refusal()

    mismatch_res = solve_exact_l1_quotient_checked([1, 2], TRIANGLE_D0)
    assert mismatch_res.is_err() and mismatch_res.is_refusal()


def test_dual_certificate_and_edge_cochain_negative_controls() -> None:
    overshoot = verify_exact_dual_witness(
        TRIANGLE_D0,
        (Fraction(21, 20), Fraction(21, 20), Fraction(21, 20)),
    )
    assert overshoot.is_err() and overshoot.is_refusal()

    non_div_free = verify_exact_dual_witness(
        TRIANGLE_D0,
        (Fraction(1), Fraction(0), Fraction(0)),
    )
    assert non_div_free.is_err() and non_div_free.is_refusal()

    bool_witness = verify_exact_dual_witness(TRIANGLE_D0, (True, False, False))
    assert bool_witness.is_err() and bool_witness.is_refusal()

    B = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    try_bad = DivergenceFreeDual.try_create(B, np.array([1.0, 0.0, 0.0]))
    assert try_bad.is_err() and try_bad.is_refusal()

    cochain = EdgeCochain(np.array([1.0, -2.0, 0.5]))
    with pytest.raises(ValueError, match="read-only"):
        cochain.values[0] = 99.0

    dual = DivergenceFreeDual.create(B, np.array([1.0, 1.0, 1.0]))
    bad_cert = PhiCertificate(
        phi1=3.0,
        residual=EdgeCochain(np.array([1.0, 1.0, 1.0])),
        dual=dual,
        dual_value=4.0,
        B=B,
    )
    assert bad_cert.verify() is False


def test_certified_pipeline_rejects_non_hex_tamper_and_mutation() -> None:
    before = FingerprintedBag.from_mapping("state", {"a": "1"})
    after = FingerprintedBag.from_mapping("state", {"a": "2"})
    tampered = FingerprintedBag.from_mapping("state", {"a": "999"})

    with pytest.raises(TypeError):
        before.data["a"] = "mutated"  # type: ignore[index]

    non_hex = TransitionCert(source_hash="z" * 64, target_hash="z" * 64, step_name="bad")
    assert non_hex.is_valid() is False
    assert non_hex.verify_against(before, after) is False

    real_cert = TransitionCert(
        source_hash=before.fingerprint(),
        target_hash=after.fingerprint(),
        step_name="step1",
    )
    assert real_cert.verify_against(before, after) is True
    assert real_cert.verify_against(before, tampered) is False

    pipe = Pipeline(
        name="p",
        steps=[Step("inc", lambda b: FingerprintedBag.from_mapping(b.name, {"a": "2"}))],
    )
    checked = pipe.run_checked(before)
    assert checked.is_ok()

    class ForgedStep(Step):
        def run(self, bag: FingerprintedBag) -> tuple[FingerprintedBag, TransitionCert]:
            nxt = FingerprintedBag.from_mapping(bag.name, {"a": "2"})
            forged = TransitionCert(
                source_hash="0" * 64,
                target_hash="0" * 64,
                step_name=self.name,
            )
            return nxt, forged

    forged_pipe = Pipeline(name="forged", steps=[ForgedStep("bad", lambda b: b)])
    forged_res = forged_pipe.run_checked(before)
    assert forged_res.is_err() and forged_res.is_refusal()


def test_phase2_value_objects_hashability_and_exact_type_equality() -> None:
    B = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    cochain = EdgeCochain(np.array([1.0, 1.0, 1.0]))
    dual = DivergenceFreeDual.create(B, np.array([1.0, 1.0, 1.0]))
    cert = PhiCertificate(phi1=3.0, residual=cochain, dual=dual, dual_value=3.0, B=B)
    exact_res = exact_rational_l1_quotient([1, 1, 1], TRIANGLE_D0)
    tag = Tag("t")
    bag = FingerprintedBag.from_mapping("b", {"k": "v"})
    tcert = TransitionCert(source_hash="a" * 64, target_hash="b" * 64, step_name="s")

    for obj in (cochain, dual, cert, exact_res, tag, bag, tcert):
        assert isinstance(hash(obj), int)

    class SubEdgeCochain(EdgeCochain):
        pass

    class SubExactL1Result(ExactL1Result):
        pass

    class SubTag(Tag):
        pass

    assert cochain != SubEdgeCochain(np.array([1.0, 1.0, 1.0]))
    assert exact_res != SubExactL1Result(
        primal_obj=exact_res.primal_obj,
        dual_obj=exact_res.dual_obj,
        duality_gap=exact_res.duality_gap,
        is_closed=exact_res.is_closed,
        is_certified=exact_res.is_certified,
        primal_alpha=exact_res.primal_alpha,
        primal_residual=exact_res.primal_residual,
        dual_witness=exact_res.dual_witness,
    )
    assert tag != SubTag("t")

