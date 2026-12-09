"""
Integration tests for tetron array surface codes, code distance, Kitaev MZM boundary
isolation, LP dual certification beyond coset search budget, and detector adequacy.
AuthorityEffect: None.
"""

from fractions import Fraction

import numpy as np

from majorana_evaluator import (
    DetectorAdequacyAudit,
    KitaevSweetSpotChain,
    TrichotomyClass,
    audit_legacy_carrier,
    build_tetron_carrier,
    certify_coset_weight_lp_dual,
    classify_residual,
    compute_coset_weight,
    kitaev_ring_parity_product,
    logical_representative,
)


def test_tetron_homology_dimensions():
    disk = build_tetron_carrier("disk", rows=2, cols=2)
    assert disk.complex.is_nilpotent() is True
    assert disk.h1_dim == 0
    assert disk.code_distance is None

    cylinder = build_tetron_carrier("cylinder", rows=2, cols=3)
    assert cylinder.complex.is_nilpotent() is True
    assert cylinder.h1_dim == 1
    assert cylinder.code_distance == 2 + 1

    torus = build_tetron_carrier("torus", rows=3, cols=4)
    assert torus.complex.is_nilpotent() is True
    assert torus.h1_dim == 2
    assert torus.code_distance == min(3, 4)


def test_torus_per_class_minimum_weights_and_lp_dual():
    torus = build_tetron_carrier("torus", rows=3, cols=4)

    col_edges = logical_representative(torus, axis="column", index=0)
    status_col, _ = classify_residual(torus.complex, col_edges)
    assert status_col == TrichotomyClass.CLOSED_RESIDUAL
    min_w_col, exact_col = compute_coset_weight(torus.complex, col_edges)
    assert exact_col is True
    assert min_w_col == 3
    lp_col = certify_coset_weight_lp_dual(torus.complex, col_edges)
    assert lp_col.lp_lower_bound == Fraction(3)
    assert lp_col.lp_certifies_exact is True

    row_edges = logical_representative(torus, axis="row", index=0)
    status_row, _ = classify_residual(torus.complex, row_edges)
    assert status_row == TrichotomyClass.CLOSED_RESIDUAL
    min_w_row, exact_row = compute_coset_weight(torus.complex, row_edges)
    assert exact_row is True
    assert min_w_row == 4
    lp_row = certify_coset_weight_lp_dual(torus.complex, row_edges)
    assert lp_row.lp_lower_bound == Fraction(4)
    assert lp_row.lp_certifies_exact is True

    diag_edges = row_edges ^ col_edges
    status_diag, _ = classify_residual(torus.complex, diag_edges)
    assert status_diag == TrichotomyClass.CLOSED_RESIDUAL
    min_w_diag, exact_diag = compute_coset_weight(torus.complex, diag_edges)
    assert exact_diag is True
    assert min_w_diag == 7
    lp_diag = certify_coset_weight_lp_dual(torus.complex, diag_edges)
    assert lp_diag.lp_lower_bound == Fraction(7)
    assert lp_diag.lp_certifies_exact is True


def test_lp_dual_certifies_6x6_torus_beyond_coset_budget():
    """
    On the 6x6 torus (rank d0 = 35, coset size 2^35), the Gray-code search is
    budget-capped (exact=False), yet the LP dual witness certifies Phi_1 = 6
    (and 12 for diagonal) without exhausting the coset.
    """
    t66 = build_tetron_carrier("torus", rows=6, cols=6)
    col_rep = logical_representative(t66, axis="column", index=0)
    rcpt = certify_coset_weight_lp_dual(t66.complex, col_rep, budget_max=64)
    assert rcpt.coset_search_exact is False
    assert rcpt.coset_upper_bound == 6
    assert rcpt.lp_lower_bound == Fraction(6)
    assert rcpt.lp_ceiling == 6
    assert rcpt.lp_certifies_exact is True
    assert rcpt.exact_gap == Fraction(0)
    assert rcpt.dual_verified is True

    # Shifted by a coboundary so raw weight exceeds 6 under a tiny budget:
    # LP lower bound stays invariant at 6 and reports the exact positive gap.
    alpha = np.zeros(t66.complex.n0, dtype=int)
    for idx in (0, 7, 14, 21, 28):
        alpha[idx] = 1
    shifted = col_rep ^ t66.complex.d0.matvec(alpha)
    rcpt_gap = certify_coset_weight_lp_dual(t66.complex, shifted, budget_max=4)
    assert rcpt_gap.coset_search_exact is False
    assert rcpt_gap.lp_lower_bound == Fraction(6)
    assert rcpt_gap.coset_upper_bound > 6
    assert rcpt_gap.lp_certifies_exact is False
    assert rcpt_gap.exact_gap == Fraction(rcpt_gap.coset_upper_bound - 6)


def test_coset_weight_budget_capping():
    torus = build_tetron_carrier("torus", rows=4, cols=4)
    res = np.zeros(torus.complex.n1, dtype=int)
    res[0] = 1
    wt, exact = compute_coset_weight(torus.complex, res, budget_max=16)
    assert exact is False
    assert wt <= 1


def test_kitaev_sweet_spot_boundary_isolation():
    chain = KitaevSweetSpotChain(length=5)
    assert chain.is_boundary_isolated() is True

    gamma_l, gamma_r = chain.boundary_modes()
    assert gamma_l == 0
    assert gamma_r == 9

    bulk_pairs = chain.bulk_pairs()
    assert len(bulk_pairs) == 4
    for u, v in bulk_pairs:
        assert u not in (0, 9)
        assert v not in (0, 9)


def test_detector_adequacy_syndrome_vs_homology_and_kernel_audit():
    """Verifies Claims MAJ-C1, MAJ-C10, and MAJ-OPEN-EVIDENCE-ADEQUACY (TFQ-1182)."""
    torus = build_tetron_carrier("torus", rows=2, cols=2)
    receipt_syn = DetectorAdequacyAudit.audit_syndrome_readout(torus)
    assert receipt_syn.is_adequate is False
    assert receipt_syn.status == "DETECTOR_INADEQUATE"
    assert receipt_syn.unresolved_pairs == 1

    receipt_hom = DetectorAdequacyAudit.audit_homology_readout(torus)
    assert receipt_hom.is_adequate is True
    assert receipt_hom.status == "DETECTOR_ADEQUATE"
    assert receipt_hom.unresolved_pairs == 0

    # Kernel measurement map audit: rho_topo = (1, 0), rho_ABS = (1, 1)
    # First coordinate map M = [[1, 0]] has diff in ker(M) -> DETECTOR_INADEQUATE
    k_inad = DetectorAdequacyAudit.audit_measurement_map(
        matrix_m=[[1, 0]],
        state_topo=[1, 0],
        state_abs=[1, 1],
        observable_name="first_coord_only",
    )
    assert k_inad.in_kernel is True
    assert k_inad.is_adequate is False
    assert k_inad.status == "DETECTOR_INADEQUATE"

    # Augmenting with independent loop/twist observable [[1, 0], [0, 1]] separates them
    k_ad = DetectorAdequacyAudit.audit_measurement_map(
        matrix_m=[[1, 0], [0, 1]],
        state_topo=[1, 0],
        state_abs=[1, 1],
        observable_name="augmented_twist_observable",
    )
    assert k_ad.in_kernel is False
    assert k_ad.is_adequate is True
    assert k_ad.status == "DETECTOR_ADEQUATE"

    # Kitaev ring spectrum vs boundary-twist parity product for L = 2..8
    for sites in range(2, 9):
        twist_rcpt = DetectorAdequacyAudit.audit_kitaev_ring_twist(sites=sites)
        assert twist_rcpt.equal_spectra_sq_neg_id is True
        assert twist_rcpt.spectrum_adequate is False
        assert twist_rcpt.onsite_parity_product == 1
        assert twist_rcpt.intersite_parity_product == -1
        assert twist_rcpt.twist_adequate is True
        assert twist_rcpt.status == "DETECTOR_ADEQUATE"

    # 3-site gap-closing negative control: Pfaffian vanishes at periodic twist -> None
    assert kitaev_ring_parity_product(3, Fraction(1, 2), Fraction(1, 2), -1) is None


def test_audit_legacy_carrier_retraction():
    """Verifies Claim MAJ-C13: Legacy carrier retraction due to identically trivial homology."""
    audit = audit_legacy_carrier()
    assert audit["legacy_supports_logical_classes"] is False
    assert audit["torus_supports_logical_classes"] is True
    assert all(dim == 0 for dim in audit["legacy_h1_dimensions"].values())
    assert all(dim == 2 for dim in audit["torus_h1_dimensions"].values())
