"""Quantum Supplements (Wave 3) package for Witnessed Difference Programme.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from .amplitude_bridge import (
    holonomy_gauge_invariant,
    quad_readout,
    quartic_readout,
    verify_exponentiation_obstruction,
)
from .born_rule_bounds import (
    BornDifferenceReport,
    NonselectionWitness,
    evaluate_born_difference,
    verify_readout_nonselection,
)
from .capacity_bounds import (
    HolevoBoundReport,
    PigeonholeConflict,
    holevo_difference_bounds,
    phase_pigeonhole_conflict,
)
from .car_response import verify_orthogonal_basis
from .entanglement_witness import (
    EntanglementWitnessCertificate,
    construct_entanglement_witness,
    partial_transpose_b,
    verify_entanglement_witness,
)
from .frame_rigidity import verify_frame_rigidity
from .hermitianization import verify_sesquilinear_symmetry
from .interference import evaluate_sorkin_i3
from .linalg_utils import (
    GMatrix,
    gmat_add,
    gmat_dagger,
    gmat_eye,
    gmat_frobenius_sq,
    gmat_is_density_matrix,
    gmat_is_hermitian,
    gmat_is_psd,
    gmat_mul,
    gmat_scale,
    gmat_sub,
    gmat_trace,
    gmat_zeros,
)
from .phase_boundary import verify_phase_boundary_telescoping
from .spectral_projectors import (
    ProjectorDifferenceReport,
    spectral_projector_difference,
    verify_davis_kahan_bound,
)
from .state_discrimination import (
    HelstromCertificate,
    compute_helstrom_bound,
    verify_helstrom_certificate,
)
from .state_effect import verify_state_effect_readout
from .toric_syndrome import compute_toric_syndrome_dimension
from .trace_norm_inequalities import (
    ContractivityReport,
    TraceNormAdditivityReport,
    schatten_1_norm_hermitian,
    schatten_2_norm_sq,
    verify_cptp_contractivity,
    verify_orthogonal_additivity,
)
from .trotter_filter import verify_trotter_pair_normalization
from .trotter_poly import evaluate_trotter_m1_dimension
from .unitary_dynamics import (
    ReachabilityCertificate,
    check_ray_reachability,
    discrete_unitary_orbit,
    pythagorean_unitary_2x2,
)
from .unitary_reach import verify_two_squares_reachability

__all__ = [
    "GMatrix",
    "gmat_zeros",
    "gmat_eye",
    "gmat_dagger",
    "gmat_add",
    "gmat_sub",
    "gmat_mul",
    "gmat_scale",
    "gmat_trace",
    "gmat_is_hermitian",
    "gmat_is_psd",
    "gmat_is_density_matrix",
    "gmat_frobenius_sq",
    "HelstromCertificate",
    "compute_helstrom_bound",
    "verify_helstrom_certificate",
    "TraceNormAdditivityReport",
    "ContractivityReport",
    "schatten_1_norm_hermitian",
    "schatten_2_norm_sq",
    "verify_orthogonal_additivity",
    "verify_cptp_contractivity",
    "ProjectorDifferenceReport",
    "spectral_projector_difference",
    "verify_davis_kahan_bound",
    "BornDifferenceReport",
    "NonselectionWitness",
    "evaluate_born_difference",
    "verify_readout_nonselection",
    "ReachabilityCertificate",
    "pythagorean_unitary_2x2",
    "check_ray_reachability",
    "discrete_unitary_orbit",
    "verify_two_squares_reachability",
    "EntanglementWitnessCertificate",
    "partial_transpose_b",
    "construct_entanglement_witness",
    "verify_entanglement_witness",
    "PigeonholeConflict",
    "HolevoBoundReport",
    "phase_pigeonhole_conflict",
    "holevo_difference_bounds",
    "quad_readout",
    "quartic_readout",
    "holonomy_gauge_invariant",
    "verify_exponentiation_obstruction",
    "verify_orthogonal_basis",
    "verify_sesquilinear_symmetry",
    "verify_frame_rigidity",
    "verify_state_effect_readout",
    "evaluate_sorkin_i3",
    "verify_phase_boundary_telescoping",
    "compute_toric_syndrome_dimension",
    "verify_trotter_pair_normalization",
    "evaluate_trotter_m1_dimension",
]
