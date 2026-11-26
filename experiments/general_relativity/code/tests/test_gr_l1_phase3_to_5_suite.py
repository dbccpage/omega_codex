"""Phase 3-5 verification suite for gr_l1 (presheaf, holonomy, router, bridge, layout).

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path

import numpy as np
import pytest

from gr_l1.application.dda.router import QuotientDescentRouter
from gr_l1.domain.cochain.dual_certificate import DivergenceFreeDual
from gr_l1.domain.cochain.holonomy import (
    evaluate_su2_triangle_holonomy,
    verify_u3_gauge_d_invariance,
)
from gr_l1.domain.cochain.presentation import AdmittedComplexV1
from gr_l1.domain.presheaf import (
    CausalEvent,
    CausalSet,
    CechCohomology,
    DecoherenceFunctional,
    DensityMatrix,
    QuantumPresheaf,
    entrywise_l1_distance,
    schatten1_distance,
)
from gr_l1.infrastructure.rust_bridge.regge_4d_receipt import (
    load_and_verify_regge_4d_receipt,
    verify_orthogonal_pentatope_parity,
)


def test_quantum_presheaf_sorkin_i3_live_initial_state_and_refusals() -> None:
    """Verify Sorkin I_3 = 0, live initial_state coupling, and ROP refusals."""
    e0 = CausalEvent(0, (0.0,))
    e1 = CausalEvent(1, (1.0,))
    cs = CausalSet.from_relations((e0, e1), ((0, 1),))

    with pytest.raises(ValueError, match="positive int"):
        DensityMatrix(dim=True, data=(complex(1.0, 0.0),))

    qp = (
        QuantumPresheaf(cs)
        .assign_state(e0, DensityMatrix.maximally_mixed(2))
        .assign_state(e1, DensityMatrix.maximally_mixed(3))
    )

    dim_refusal = qp.restriction(e1, e0)
    assert dim_refusal.is_err() and dim_refusal.is_refusal()
    assert dim_refusal.error.code == "INCOMPATIBLE_DIMENSION"

    order_refusal = qp.restriction(e0, e1)
    assert order_refusal.is_err() and order_refusal.is_refusal()
    assert order_refusal.error.code == "ORDER_VIOLATION"

    df_pure = DecoherenceFunctional(qp, DensityMatrix.pure_state((1.0 + 0j, 0.0 + 0j)))
    df_mixed = DecoherenceFunctional(qp, DensityMatrix.maximally_mixed(2))
    val_pure = df_pure.evaluate((e0, e1), (e0, e1))
    val_mixed = df_mixed.evaluate((e0, e1), (e0, e1))
    assert val_pure.is_ok() and val_mixed.is_ok()
    assert val_pure.value != val_mixed.value
    assert abs(df_pure.sorkin_third_order((e0, e1), (e0,), (e1,))) < 1e-12

    unnorm = DensityMatrix(dim=2, data=(1.0 + 0j, 0j, 0j, 1.0 + 0j))
    unnorm_res = DecoherenceFunctional(qp, unnorm).evaluate((e0,), (e0,))
    assert unnorm_res.is_err() and unnorm_res.is_refusal()


def test_presheaf_schatten1_vs_entrywise_l1_norms() -> None:
    """Verify honest distinction between Schatten-1 trace distance and entrywise L1."""
    a = DensityMatrix.pure_state((1.0 + 0j, 0.0 + 0j))
    b = DensityMatrix.pure_state((0.0 + 0j, 1.0 + 0j))
    assert abs(schatten1_distance(a, b) - 1.0) < 1e-12
    assert abs(entrywise_l1_distance(a, b) - 2.0) < 1e-12

    e0, e1 = CausalEvent(0), CausalEvent(1)
    cs = CausalSet.from_relations((e0, e1), ((0, 1),))
    qp = (
        QuantumPresheaf(cs)
        .assign_state(e0, a)
        .assign_state(e1, DensityMatrix.maximally_mixed(4))
    )
    coh = CechCohomology(qp)
    assert 0.0 <= coh.h1_obstruction() <= 1.0


def test_salvaged_holonomy_and_u3_gauge_invariance() -> None:
    """Verify SU(2) triangle holonomy and seeded U(3) gauge D-invariance."""
    hol = evaluate_su2_triangle_holonomy()
    assert abs(hol.trace_loop) <= 2.0 + 1e-12
    assert 0.0 <= hol.alpha_eff <= np.pi

    inv = verify_u3_gauge_d_invariance(seed=17)
    assert inv.invariant_within_tol is True
    assert inv.difference < 1e-12
    assert inv.authority_effect == "None"


def test_router_level2_exact_l1_and_stateless_tape() -> None:
    """Verify Level-2 exact LP acceptance and fresh tape per execution."""
    d0 = np.array([[-1.0, 1.0], [1.0, -1.0]])
    d1 = np.zeros((0, 2))
    d0_ext = np.array([[-1.0, 1.0, 1.0], [1.0, -1.0, 1.0]])
    w = np.array([1.0, 1.0])

    router = QuotientDescentRouter(d0, d1)
    status1, tape1, res1 = router.route_and_execute(w, d0_ext=d0_ext, w_ext=w)
    status2, tape2, res2 = router.route_and_execute(w, d0_ext=d0_ext, w_ext=w)

    assert status1 == "LEVEL_2_EXTENSION"
    assert status2 == "LEVEL_2_EXTENSION"
    assert res1 == 0.0 and res2 == 0.0
    assert tape1 == tape2


def test_dual_witness_and_admitted_complex_negative_controls() -> None:
    """Refuse infeasible dual witnesses and non-nilpotent complex matrices."""
    b_mat = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    bad_norm = DivergenceFreeDual.try_create(b_mat, np.array([1.05, 1.05, 1.05]))
    assert bad_norm.is_err() and bad_norm.is_refusal()

    bad_div = DivergenceFreeDual.try_create(b_mat, np.array([1.0, 0.0, 0.0]))
    assert bad_div.is_err() and bad_div.is_refusal()

    bad_complex = AdmittedComplexV1.try_create(
        d0=((-1, 1, 0), (0, -1, 1), (1, 0, -1)),
        d1=((1, 1, 0),),
    )
    assert bad_complex.is_err() and bad_complex.is_refusal()

    good_complex = AdmittedComplexV1.try_create(
        d0=((-1, 1, 0), (0, -1, 1), (1, 0, -1)),
        d1=((1, 1, 1),),
    )
    assert good_complex.is_ok()


def test_rust_regge_4d_receipt_verification_and_parity(tmp_path: Path) -> None:
    """Verify committed Rust fixture over Fraction and Python Cayley-Menger parity."""
    receipt_res = load_and_verify_regge_4d_receipt()
    assert receipt_res.is_ok()
    receipt = receipt_res.value
    assert receipt.orthogonal_pentatope.signed_volume == Fraction(1, 24)
    assert receipt.orthogonal_pentatope.volume_squared == Fraction(1, 576)
    assert receipt.closed_s4_pentatopes == 240

    parity = verify_orthogonal_pentatope_parity(receipt)
    assert parity.is_ok()
    assert abs(parity.value - 1.0 / 576.0) < 1e-12

    tampered = tmp_path / "bad_receipt.json"
    tampered.write_text(
        json.dumps(
            {
                "authority_effect": "None",
                "scalar": "BigRational",
                "float_arithmetic": False,
                "flat_einstein_hilbert": "0",
                "orthogonal_pentatope": {
                    "signed_volume": "1/24",
                    "volume_squared": "1/577",
                    "euler_characteristic": 1,
                    "closure": True,
                    "nondegenerate": True,
                    "simple": True,
                },
                "closed_s4": {"euler_characteristic": 2, "pentatopes": 240, "vertices": 32},
                "refinement": {"children": 16, "volume_conserved": True},
            }
        ),
        encoding="utf-8",
    )
    bad_res = load_and_verify_regge_4d_receipt(tampered)
    assert bad_res.is_err() and bad_res.is_refusal()


def test_code_directory_contains_zero_non_test_python_files() -> None:
    """Confirm Phase 2-5 migration left zero legacy .py modules directly in code/."""
    code_dir = Path(__file__).resolve().parents[1]
    remaining = sorted(p.name for p in code_dir.glob("*.py"))
    assert remaining == []
