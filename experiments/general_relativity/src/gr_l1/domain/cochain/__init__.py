"""Cochain, network, and dual-certificate value objects for gr_l1.domain.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.domain.cochain.dual_certificate import (
    DivergenceFreeDual,
    PhiCertificate,
    verify_exact_dual_witness,
    verify_exact_primal_dual_certificate,
)
from gr_l1.domain.cochain.holonomy import (
    GaugeInvarianceReceipt,
    TriangleHolonomyResult,
    evaluate_dual_cell_bianchi_word,
    evaluate_spin2_lift_and_memory,
    evaluate_su2_triangle_holonomy,
    ordered_dual_cell_bianchi_word,
    spin_lift_order,
    spin_lift_test,
    verify_dual_cell_bianchi_word,
    verify_spin2_element,
    verify_spin2_lift,
    verify_u3_gauge_d_invariance,
)
from gr_l1.domain.cochain.l1_functor import evaluate_forgetful_functor_l1_l2
from gr_l1.domain.cochain.l1_seminorm import EdgeCochain
from gr_l1.domain.cochain.network import (
    Network,
    build_face_boundary,
    build_incidence,
    build_tetrahedron_boundary,
    curl,
    detect_tetrahedra,
    five_simplex_boundary_sum,
    four_simplex_boundary_sum,
    gradient,
    six_simplex_boundary_sum,
    tetrahedral_boundary_sum,
)
from gr_l1.domain.cochain.presentation import (
    AdmittedComplexV1,
    ExactnessCertificate,
    LinearRepairProblem,
    QuotientDistanceCertificate,
    exact_equal,
)
from gr_l1.domain.cochain.relative_extension import (
    check_graded_tensor_sign,
    check_lattice_anisotropy,
    check_triangle_attachment,
    coarse_loss,
    integral_extensions,
    lattice_anisotropy,
    loss_cocycle,
    relative_triangle_attachment,
    snf_invariants_2x2,
    tensor_sign,
    triangle_attachment,
    verify_restriction_contractivity_and_loss,
)

__all__ = [
    "AdmittedComplexV1",
    "DivergenceFreeDual",
    "EdgeCochain",
    "ExactnessCertificate",
    "GaugeInvarianceReceipt",
    "LinearRepairProblem",
    "Network",
    "PhiCertificate",
    "QuotientDistanceCertificate",
    "TriangleHolonomyResult",
    "build_face_boundary",
    "build_incidence",
    "build_tetrahedron_boundary",
    "check_graded_tensor_sign",
    "check_lattice_anisotropy",
    "check_triangle_attachment",
    "coarse_loss",
    "curl",
    "detect_tetrahedra",
    "evaluate_dual_cell_bianchi_word",
    "evaluate_forgetful_functor_l1_l2",
    "evaluate_spin2_lift_and_memory",
    "evaluate_su2_triangle_holonomy",
    "exact_equal",
    "five_simplex_boundary_sum",
    "four_simplex_boundary_sum",
    "gradient",
    "integral_extensions",
    "lattice_anisotropy",
    "loss_cocycle",
    "ordered_dual_cell_bianchi_word",
    "relative_triangle_attachment",
    "six_simplex_boundary_sum",
    "snf_invariants_2x2",
    "spin_lift_order",
    "spin_lift_test",
    "tensor_sign",
    "tetrahedral_boundary_sum",
    "triangle_attachment",
    "verify_dual_cell_bianchi_word",
    "verify_exact_dual_witness",
    "verify_exact_primal_dual_certificate",
    "verify_restriction_contractivity_and_loss",
    "verify_spin2_element",
    "verify_spin2_lift",
    "verify_u3_gauge_d_invariance",
]
