# ruff: noqa: F401
"""omega_engines.quantum

Pure-Python (numpy/scipy) port of the Rust ``omega_engines::quantum`` modules.

Density-matrix machinery is reused from
``omega_linear_algebra.density`` (NumericalDensityMatrix / DensityMatrixConfig /
DensityMatrixCandidate) -- it is NOT reimplemented here. These modules add the
engine-level surfaces (density construction reports, entropy observables,
process / Choi matrices, POVMs, packed Hermitian storage, h1 density bridge,
harmonic density, diagnostics).
"""

from .entropy import (
    EntropyError,
    shannon_lossy_normalized,
    shannon,
    shannon_checked,
    magnitude_entropy_lossy,
    magnitude_entropy,
    entropy_change_rate,
    is_converging,
    is_converging_checked,
)

from .quantum_density_engine import (
    QuantumDensityEngine,
    DensityConstruction,
    DensityConstructionReport,
)

from .quantum_channel import (
    StateSpace,
    OmegaQuantumChannel,
    CPTPChannel,
)

from .process_matrix_engine import (
    ProcessMatrixError,
    LabIoDim,
    ChoiMatrix,
    ProcessMatrix,
    CausalOrder,
    CausalMixture,
    QuantumSwitch,
    CPTPChoi,
    apply_via_choi,
    choi_from_kraus,
    kraus_from_choi,
)

from .quantum_information_engine import (
    QuantumInfoError,
    Povm,
    WignerGrid,
    wigner_matrix,
    wigner_qp_point,
)

from .packed_hermitian import (
    PackedHermitian,
    PackedHermitianError,
)

from .density_diagnostics import (
    DensityDiagnostics,
    DensityDiagnosticViolation,
)

from .density_from_h1 import (
    H1Sector,
    SectorMassCertificate,
    H1SectorDecomposition,
    PhaseWitnessKind,
    PhaseWitness,
    H1Density,
    edge_sector_decomposition,
    incidence_sector_decomposition,
    diagonal_density_from_h1,
    density_from_h1,
    rank_one_density_from_residual,
    rank_one_density_from_residual_checked,
    density_from_h1_with_phase_witness,
    incidence_density_from_h1,
    density_for_carrier_dim,
    density_from_sectors_diagonal,
    density_from_sectors_with_phase,
    l1_sector_decomposition,
    diagonal_residual_density_diagnostic,
    l2_raw_amplitude_diagnostic,
    conditional_phase_witness_lift,
)

from .harmonic_density import (
    harmonic_density,
    density_from_harmonics,
)

from .cycle_space_projector import compute_harmonic_basis as compute_harmonic_basis

from .residual_density_bridge import (
    ResidualDensityConstruction,
    ResidualDensityDiagnostics,
    ResidualDensityReport,
    BranchResidualCandidate,
    BranchResidualCandidateDiagnostic,
    BranchResidualSearchReport,
    edge_residual_density_report,
    incidence_residual_density_report,
    residual_density_report_from_sectors,
    coarse_grain_residual_density_report,
    branch_residual_search_report,
    residual_channel_pushforward_report,
)

from .gomc_diagnostics import (
    GomcDiagnosticConfig,
    GomcDiagnosticReport,
    LocalGreenGlobalRedDiagnostic,
    edge_gomc_diagnostic_report,
    incidence_gomc_diagnostic_report,
    build_gomc_diagnostic_report,
    local_green_global_red_diagnostic,
)

from .reasoning_density import (
    ReasoningDensityConfig,
    ReasoningDensityReport,
    DensityTrajectory,
    sequence_ensemble_density,
    window_density_trajectory,
)

from .complex_quantum_density_engine import (
    ComplexQuantumDensityEngine,
    complex_to_real_block,
)
