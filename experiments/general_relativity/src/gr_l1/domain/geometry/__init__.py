"""Simplicial, finite-cochain, and poset geometry primitives for gr_l1.domain.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.domain.geometry.complex import (
    SimplicialComplex,
    build_4simplex_boundary_3sphere,
    build_5simplex_boundary_4sphere,
    build_flat_torus_2d,
    build_simplex_boundary_complex,
)
from gr_l1.domain.geometry.finite_cochain_complex import (
    COEFFICIENT_DOMAIN,
    FiniteCochainComplex,
    Matrix,
    Scalar,
    Vector,
    coerce_vector,
)
from gr_l1.domain.geometry.higher_simplex_assembly import (
    SimplexComplex,
    assemble_from_network,
    boundary_matrix,
    boundary_operators,
    boundary_sum,
    combinatorial_simplices,
    detect_simplices,
    discover_higher_cells_for_lift,
    exact_quotient_l1_distance,
    filter_simplices_by_skeleton,
    nilpotency_report,
    rational_boundary_matrix,
    verify_nilpotency,
)
from gr_l1.domain.geometry.poset import Extension, Poset
from gr_l1.domain.geometry.simplex import (
    Simplex,
    cayley_menger_volume_sq,
    compute_hinge_deficit_angle,
    compute_simplex_dihedral_angles,
    four_simplex_dihedral_angle,
    reconstruct_simplex_coordinates,
    regular_simplex_dihedral_angle,
    simplex_volume,
    tetrahedron_dihedral_angle,
)

__all__ = [
    "COEFFICIENT_DOMAIN",
    "Extension",
    "FiniteCochainComplex",
    "Matrix",
    "Poset",
    "Scalar",
    "Simplex",
    "SimplexComplex",
    "SimplicialComplex",
    "Vector",
    "assemble_from_network",
    "boundary_matrix",
    "boundary_operators",
    "boundary_sum",
    "build_4simplex_boundary_3sphere",
    "build_5simplex_boundary_4sphere",
    "build_flat_torus_2d",
    "build_simplex_boundary_complex",
    "cayley_menger_volume_sq",
    "coerce_vector",
    "combinatorial_simplices",
    "compute_hinge_deficit_angle",
    "compute_simplex_dihedral_angles",
    "detect_simplices",
    "discover_higher_cells_for_lift",
    "exact_quotient_l1_distance",
    "filter_simplices_by_skeleton",
    "four_simplex_dihedral_angle",
    "nilpotency_report",
    "rational_boundary_matrix",
    "reconstruct_simplex_coordinates",
    "regular_simplex_dihedral_angle",
    "simplex_volume",
    "tetrahedron_dihedral_angle",
    "verify_nilpotency",
]
