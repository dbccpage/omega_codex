import math
import numpy as np
import pytest

from omega_contracts import AuthorityEffect
from omega_engines.quantum import (
    ResidualDensityConstruction,
    BranchResidualCandidate,
    edge_residual_density_report,
    incidence_residual_density_report,
    coarse_grain_residual_density_report,
    branch_residual_search_report,
    residual_channel_pushforward_report,
    GomcDiagnosticConfig,
    edge_gomc_diagnostic_report,
    ReasoningDensityConfig,
    sequence_ensemble_density,
    window_density_trajectory,
    ComplexQuantumDensityEngine,
)
from omega_engines import (
    ObstructionSearchPoint,
    ObstructionBranchCandidate,
    ObstructionBranchSearchConfig,
    ObstructionImprovementTier,
    ObstructionBranchVerdict,
    obstruction_branch_search_report,
    StreamingEngine,
)
from omega_linear_algebra.density import (
    DensityMatrixConfig,
    NumericalDensityMatrix,
    DimensionMismatch,
    InvalidTopK,
    ZeroDimension,
    NonFiniteEntry,
    NegativeWeight,
    WeightSumNotOne,
)


def assert_close(actual: float, expected: float, tol: float = 1e-10):
    assert abs(actual - expected) <= tol, f"actual={actual}, expected={expected}"


# =====================================================================
# 1. Residual Density Bridge Tests
# =====================================================================


def test_edge_report_normalizes_weights_and_builds_diagonal_density():
    report = edge_residual_density_report([2.0, -3.0, 0.0])
    assert report is not None
    assert report.diagnostics.construction == ResidualDensityConstruction.EdgeDiagonal
    assert report.diagnostics.source_count == 3
    assert report.diagnostics.dim == 3
    assert_close(report.diagnostics.raw_l1_mass, 5.0)
    assert_close(report.diagnostics.sector_weights[0], 2.0)
    assert_close(report.diagnostics.sector_weights[1], 3.0)
    assert_close(report.diagnostics.sector_probabilities[0], 0.4)
    assert_close(report.diagnostics.sector_probabilities[1], 0.6)
    assert_close(report.diagnostics.trace, 1.0)
    assert_close(report.diagnostics.l1_coherence, 0.0)
    assert report.diagnostics.dominant_sector == 1
    assert report.diagnostics.entropy > 0.0
    assert report.diagnostics.authority_effect == AuthorityEffect.None_


def test_edge_report_handles_zero_mass_and_rejects_non_finite_residuals():
    assert edge_residual_density_report([1e-14, -1e-14]) is None
    with pytest.raises(ValueError, match="non-finite"):
        edge_residual_density_report([1.0, float("nan")])


def test_incidence_report_conserves_mass_and_authority_none():
    edges = [(0, 1), (1, 2)]
    report = incidence_residual_density_report(3, edges, [2.0, -4.0])
    assert report is not None
    assert (
        report.diagnostics.construction == ResidualDensityConstruction.IncidenceDiagonal
    )
    assert report.diagnostics.source_count == 2
    assert report.diagnostics.dim == 3
    assert_close(report.diagnostics.raw_l1_mass, 6.0)
    assert_close(report.diagnostics.sector_weights[0], 1.0)
    assert_close(report.diagnostics.sector_weights[1], 3.0)
    assert_close(report.diagnostics.sector_weights[2], 2.0)
    assert_close(report.diagnostics.sector_probabilities[0], 1.0 / 6.0)
    assert_close(report.diagnostics.sector_probabilities[1], 0.5)
    assert_close(report.diagnostics.sector_probabilities[2], 1.0 / 3.0)
    assert_close(report.diagnostics.trace, 1.0)
    assert report.diagnostics.authority_effect == AuthorityEffect.None_


def test_incidence_report_rejects_shape_errors():
    edges = [(0, 1), (1, 2)]
    with pytest.raises(ValueError, match="does not match edge count"):
        incidence_residual_density_report(3, edges, [1.0])

    with pytest.raises(ValueError, match="outside node carrier"):
        incidence_residual_density_report(2, edges, [1.0, 2.0])


def test_coarse_grain_merges_sectors_and_remains_authority_none():
    report = edge_residual_density_report([1.0, -1.0])
    assert report is not None
    coarse = coarse_grain_residual_density_report(report, [0, 0])
    assert (
        coarse.diagnostics.construction
        == ResidualDensityConstruction.CoarseGrainedDiagonal
    )
    assert coarse.diagnostics.source_count == 2
    assert coarse.diagnostics.dim == 1
    assert_close(coarse.diagnostics.sector_weights[0], 2.0)
    assert_close(coarse.diagnostics.sector_probabilities[0], 1.0)
    assert_close(coarse.diagnostics.trace, 1.0)
    assert_close(coarse.diagnostics.entropy, 0.0)
    assert_close(coarse.diagnostics.purity, 1.0)
    assert_close(coarse.diagnostics.l1_coherence, 0.0)
    assert coarse.diagnostics.authority_effect == AuthorityEffect.None_


def test_coarse_grain_preserves_probability_mass_on_coarser_carrier():
    report = edge_residual_density_report([2.0, -3.0, 5.0])
    assert report is not None
    coarse = coarse_grain_residual_density_report(report, [0, 1, 0])
    assert coarse.diagnostics.dim == 2
    assert_close(coarse.diagnostics.raw_l1_mass, 10.0)
    assert_close(coarse.diagnostics.sector_weights[0], 7.0)
    assert_close(coarse.diagnostics.sector_weights[1], 3.0)
    assert_close(coarse.diagnostics.sector_probabilities[0], 0.7)
    assert_close(coarse.diagnostics.sector_probabilities[1], 0.3)
    assert_close(coarse.diagnostics.purity, 0.58)
    assert coarse.diagnostics.dominant_sector == 0


def test_coarse_grain_rejects_label_count_mismatch():
    report = edge_residual_density_report([1.0, 2.0])
    assert report is not None
    with pytest.raises(ValueError, match="does not match sector count"):
        coarse_grain_residual_density_report(report, [0])


def test_branch_search_normalizes_proposal_masses_and_ranks_candidates():
    report = branch_residual_search_report(
        [
            BranchResidualCandidate("Repair", 3.0),
            BranchResidualCandidate("FaceFill", 0.0),
            BranchResidualCandidate("SoftRepair", 1.0),
        ]
    )
    assert report is not None
    assert report.density.density.dim() == 3
    assert_close(report.total_mass, 4.0)
    assert_close(report.trace, 1.0)
    assert_close(report.candidates[0].proposal_probability, 0.75)
    assert report.candidates[0].rank == 1
    assert report.candidates[1].rank == 3
    assert report.candidates[2].rank == 2
    assert report.dominant_branch == 0
    assert report.authority_effect == AuthorityEffect.None_


def test_branch_search_rejects_invalid_masses_and_zero_total_mass():
    assert branch_residual_search_report([]) is None
    assert (
        branch_residual_search_report([BranchResidualCandidate("NoImprove", 0.0)])
        is None
    )
    with pytest.raises(ValueError, match="finite and nonnegative"):
        branch_residual_search_report([BranchResidualCandidate("Bad", -1.0)])
    with pytest.raises(ValueError, match="labels"):
        branch_residual_search_report([BranchResidualCandidate(" ", 1.0)])


def test_channel_pushforward_preserves_mass_and_authority_none():
    report = edge_residual_density_report([2.0, -6.0])
    assert report is not None
    pushed = residual_channel_pushforward_report(report, [[1.0, 0.0], [0.25, 0.75]])
    assert (
        pushed.diagnostics.construction
        == ResidualDensityConstruction.ChannelPushforwardDiagonal
    )
    assert pushed.diagnostics.dim == 2
    assert_close(pushed.diagnostics.raw_l1_mass, 8.0)
    assert_close(pushed.diagnostics.sector_weights[0], 3.5)
    assert_close(pushed.diagnostics.sector_weights[1], 4.5)
    assert_close(pushed.diagnostics.sector_probabilities[0], 0.4375)
    assert_close(pushed.diagnostics.sector_probabilities[1], 0.5625)
    assert_close(pushed.diagnostics.trace, 1.0)
    assert_close(pushed.diagnostics.l1_coherence, 0.0)
    assert pushed.diagnostics.authority_effect == AuthorityEffect.None_


def test_channel_pushforward_can_change_carrier_dimension():
    report = edge_residual_density_report([1.0, 1.0])
    assert report is not None
    pushed = residual_channel_pushforward_report(
        report, [[0.5, 0.5, 0.0], [0.0, 0.25, 0.75]]
    )
    assert pushed.diagnostics.dim == 3
    assert_close(pushed.diagnostics.raw_l1_mass, 2.0)
    assert_close(pushed.diagnostics.sector_probabilities[0], 0.25)
    assert_close(pushed.diagnostics.sector_probabilities[1], 0.375)
    assert_close(pushed.diagnostics.sector_probabilities[2], 0.375)
    assert_close(pushed.diagnostics.trace, 1.0)


def test_channel_pushforward_rejects_invalid_transition_shape_and_mass():
    report = edge_residual_density_report([1.0, 1.0])
    assert report is not None
    with pytest.raises(ValueError, match="row count"):
        residual_channel_pushforward_report(report, [[1.0, 0.0]])
    with pytest.raises(ValueError, match="target dimension"):
        residual_channel_pushforward_report(report, [[1.0, 0.0], [1.0]])
    with pytest.raises(ValueError, match="negative"):
        residual_channel_pushforward_report(report, [[1.0, 0.0], [-0.1, 1.1]])
    with pytest.raises(ValueError, match="not stochastic"):
        residual_channel_pushforward_report(report, [[1.0, 0.0], [0.25, 0.25]])


# =====================================================================
# 2. Obstruction Branch Search Tests
# =====================================================================


def test_phi_descent_dominates_branch_proposal_mass():
    before = ObstructionSearchPoint(3.0, 0.0, 0.8)
    report = obstruction_branch_search_report(
        before,
        [
            ObstructionBranchCandidate(
                "AdjoinRepairGenerator",
                ObstructionSearchPoint(0.0, 0.0, None),
                "replays exact lifted Phi1 certificate",
            ),
            ObstructionBranchCandidate(
                "FaceFill",
                ObstructionSearchPoint(3.0, 3.0, 0.8),
                "adds closure charge",
            ),
        ],
        ObstructionBranchSearchConfig.default(),
    )
    assert report.best_descent_candidate == 0
    assert report.candidates[0].improvement_tier == ObstructionImprovementTier.Phi1
    assert report.candidates[1].verdict == ObstructionBranchVerdict.RejectedNoDescent
    assert report.candidates[0].rank == 1
    assert_close(report.candidates[0].proposal_probability, 1.0)
    assert report.authority_effect == AuthorityEffect.None_
    assert report.branch_density is not None
    assert report.branch_density.authority_effect == AuthorityEffect.None_


def test_gamma_and_xi_only_fire_after_higher_tiers_tie():
    before = ObstructionSearchPoint(2.0, 5.0, 0.9)
    report = obstruction_branch_search_report(
        before,
        [
            ObstructionBranchCandidate(
                "GammaRepair",
                ObstructionSearchPoint(2.0, 3.0, 0.95),
                "secondary closure descent",
            ),
            ObstructionBranchCandidate(
                "XiRepair",
                ObstructionSearchPoint(2.0, 5.0, 0.25),
                "tertiary diagnostic descent",
            ),
            ObstructionBranchCandidate(
                "BadTrade",
                ObstructionSearchPoint(2.1, 0.0, 0.0),
                "improves lower tiers while worsening Phi1",
            ),
        ],
        ObstructionBranchSearchConfig.default(),
    )
    assert report.candidates[0].improvement_tier == ObstructionImprovementTier.Gamma2
    assert report.candidates[1].improvement_tier == ObstructionImprovementTier.Xi
    assert report.candidates[2].improvement_tier == ObstructionImprovementTier.None_
    assert report.best_descent_candidate == 0
    assert (
        report.candidates[0].proposal_probability
        > report.candidates[1].proposal_probability
    )


def test_zero_improvement_has_no_branch_density():
    report = obstruction_branch_search_report(
        ObstructionSearchPoint(1.0, 1.0, 0.5),
        [
            ObstructionBranchCandidate(
                "NoOp",
                ObstructionSearchPoint(1.0, 1.0, 0.5),
                "identity probe",
            )
        ],
        ObstructionBranchSearchConfig.default(),
    )
    assert report.best_descent_candidate is None
    assert report.branch_density is None
    assert report.candidates[0].rank == 0
    assert report.candidates[0].proposal_probability == 0.0
    assert report.candidates[0].authority_effect == AuthorityEffect.None_


def test_invalid_points_and_labels_reject():
    with pytest.raises(ValueError, match="before Phi1"):
        obstruction_branch_search_report(
            ObstructionSearchPoint(float("nan"), 0.0, None),
            [],
            ObstructionBranchSearchConfig.default(),
        )

    with pytest.raises(ValueError, match="label"):
        obstruction_branch_search_report(
            ObstructionSearchPoint(1.0, 0.0, None),
            [
                ObstructionBranchCandidate(
                    " ",
                    ObstructionSearchPoint(0.0, 0.0, None),
                    "empty label",
                )
            ],
            ObstructionBranchSearchConfig.default(),
        )

    with pytest.raises(ValueError, match="candidate Xi"):
        obstruction_branch_search_report(
            ObstructionSearchPoint(1.0, 0.0, None),
            [
                ObstructionBranchCandidate(
                    "BadXi",
                    ObstructionSearchPoint(0.0, 0.0, float("inf")),
                    "invalid xi",
                )
            ],
            ObstructionBranchSearchConfig.default(),
        )


# =====================================================================
# 3. GOMC Diagnostics Tests
# =====================================================================


def test_gomc_report_composes_density_observer_channel_and_branch_search():
    config = GomcDiagnosticConfig(
        observer_labels=[0, 0, 1],
        channel_transition=[[0.25, 0.75], [0.5, 0.5]],
        branch_candidates=[
            BranchResidualCandidate("exact-lift", 1.0),
            BranchResidualCandidate("soft-lift", 3.0),
        ],
    )
    report = edge_gomc_diagnostic_report([2.0, -3.0, 5.0], config)
    assert report is not None
    assert report.global_report.diagnostics.dim == 3
    assert report.observer is not None
    assert report.observer.diagnostics.dim == 2
    assert report.channel is not None
    assert report.channel.diagnostics.dim == 2
    assert report.branch_search is not None
    assert len(report.branch_search.candidates) == 2
    assert report.branch_search.dominant_branch == 1
    assert report.authority_effect == AuthorityEffect.None_
    assert report.global_report.diagnostics.authority_effect == AuthorityEffect.None_
    assert report.observer.diagnostics.authority_effect == AuthorityEffect.None_
    assert report.channel.diagnostics.authority_effect == AuthorityEffect.None_
    assert report.branch_search.authority_effect == AuthorityEffect.None_


def test_lggr_detects_local_pure_observer_with_global_residual_mass():
    config = GomcDiagnosticConfig(observer_labels=[0, 0])
    report = edge_gomc_diagnostic_report([1.0, -1.0], config)
    assert report is not None
    lggr = report.lggr
    assert lggr is not None
    assert lggr.local_green
    assert lggr.global_red
    assert lggr.detected
    assert_close(lggr.local_purity, 1.0)
    assert_close(lggr.global_raw_l1_mass, 2.0)
    assert lggr.observer_dim == 1
    assert lggr.global_dim == 2
    assert lggr.authority_effect == AuthorityEffect.None_


def test_zero_residual_has_no_gomc_density_payload():
    report = edge_gomc_diagnostic_report([0.0, 0.0], GomcDiagnosticConfig.default())
    assert report is None


def test_gomc_report_rejects_invalid_observer_and_channel_shapes():
    with pytest.raises(ValueError, match="does not match sector count"):
        edge_gomc_diagnostic_report(
            [1.0, 2.0], GomcDiagnosticConfig(observer_labels=[0])
        )

    with pytest.raises(ValueError, match="does not match source sector count"):
        edge_gomc_diagnostic_report(
            [1.0, 2.0], GomcDiagnosticConfig(channel_transition=[[1.0]])
        )


def test_gomc_report_rejects_invalid_thresholds():
    with pytest.raises(ValueError, match="local green purity threshold"):
        edge_gomc_diagnostic_report(
            [1.0], GomcDiagnosticConfig(local_green_purity_threshold=1.1)
        )

    with pytest.raises(ValueError, match="global red Phi1 threshold"):
        edge_gomc_diagnostic_report(
            [1.0], GomcDiagnosticConfig(global_red_phi1_threshold=float("nan"))
        )


# =====================================================================
# 4. Reasoning Density Tests
# =====================================================================


def test_sequence_ensemble_of_distinct_rows_is_mixed():
    rows = [[12.0, 0.0], [0.0, 12.0]]
    density, report = sequence_ensemble_density(
        rows, None, ReasoningDensityConfig.default(), DensityMatrixConfig.default()
    )
    assert density.von_neumann_entropy() > 1e-4
    assert density.purity() < 1.0 - 1e-4
    assert report.source_count == 2


def test_identical_repeated_rows_remain_near_pure():
    rows = [[3.0, 1.0, -2.0], [3.0, 1.0, -2.0]]
    density, _ = sequence_ensemble_density(
        rows, None, ReasoningDensityConfig.default(), DensityMatrixConfig.default()
    )
    assert_close(density.purity(), 1.0)
    assert_close(density.von_neumann_entropy(), 0.0)


def test_custom_weights_bias_the_mixture():
    rows = [[12.0, 0.0], [0.0, 12.0]]
    weights = [9.0, 1.0]
    density, _ = sequence_ensemble_density(
        rows, weights, ReasoningDensityConfig.default(), DensityMatrixConfig.default()
    )
    assert density.rho()[0, 0].real > density.rho()[1, 1].real


def test_top_k_changes_effective_support_and_rejects_zero():
    rows = [[10.0, 9.0, 0.0]]
    all_cfg = ReasoningDensityConfig(top_k=None)
    top_one = ReasoningDensityConfig(top_k=1)

    all_density, _ = sequence_ensemble_density(
        rows, None, all_cfg, DensityMatrixConfig.default()
    )
    top_density, _ = sequence_ensemble_density(
        rows, None, top_one, DensityMatrixConfig.default()
    )

    assert all_density.rho()[1, 1].real > 0.0
    assert_close(top_density.rho()[1, 1].real, 0.0)

    with pytest.raises(InvalidTopK):
        sequence_ensemble_density(
            rows, None, ReasoningDensityConfig(top_k=0), DensityMatrixConfig.default()
        )


def test_invalid_rows_and_weights_are_rejected():
    with pytest.raises(ZeroDimension):
        sequence_ensemble_density(
            [[]], None, ReasoningDensityConfig.default(), DensityMatrixConfig.default()
        )

    with pytest.raises(DimensionMismatch):
        sequence_ensemble_density(
            [[1.0, 2.0], [1.0]],
            None,
            ReasoningDensityConfig.default(),
            DensityMatrixConfig.default(),
        )

    with pytest.raises(NonFiniteEntry):
        sequence_ensemble_density(
            [[1.0, float("nan")]],
            None,
            ReasoningDensityConfig.default(),
            DensityMatrixConfig.default(),
        )

    with pytest.raises(NegativeWeight):
        sequence_ensemble_density(
            [[1.0], [2.0]],
            [1.0, -1.0],
            ReasoningDensityConfig.default(),
            DensityMatrixConfig.default(),
        )

    with pytest.raises(WeightSumNotOne):
        sequence_ensemble_density(
            [[1.0], [2.0]],
            [0.0, 0.0],
            ReasoningDensityConfig.default(),
            DensityMatrixConfig.default(),
        )


def test_window_trajectory_creates_expected_windows():
    rows = [
        [5.0, 0.0],
        [4.0, 1.0],
        [1.0, 4.0],
        [0.0, 5.0],
        [2.5, 2.5],
    ]
    trajectory = window_density_trajectory(
        rows, 2, 2, ReasoningDensityConfig.default(), DensityMatrixConfig.default()
    )
    assert len(trajectory.states) == 2
    assert len(trajectory.reports) == 2
    assert trajectory.reports[0].source_count == 2


def test_window_trajectory_defaults_to_sequential_timestamps():
    rows = [
        [5.0, 0.0],
        [4.0, 1.0],
        [1.0, 4.0],
        [0.0, 5.0],
    ]
    trajectory = window_density_trajectory(
        rows, 2, 1, ReasoningDensityConfig.default(), DensityMatrixConfig.default()
    )
    assert trajectory.timestamps == [0.0, 1.0, 2.0]


# =====================================================================
# 5. Complex Quantum Density Engine Tests
# =====================================================================


def test_complex_state_from_embedding_polar_form():
    embedding = [2.0, 1.0]

    def phase_fn(i, x):
        return math.pi / 2 if i == 1 else 0.0

    psi = ComplexQuantumDensityEngine.complex_state_from_embedding(embedding, phase_fn)
    assert psi.shape == (2,)
    # check magnitude
    sum_exp = math.exp(2.0) + math.exp(1.0)
    p0 = math.exp(2.0) / sum_exp
    p1 = math.exp(1.0) / sum_exp
    assert_close(abs(psi[0]), math.sqrt(p0))
    assert_close(abs(psi[1]), math.sqrt(p1))
    assert_close(psi[0].imag, 0.0)
    assert psi[1].imag > 0.0  # since phase is pi/2


def test_apply_complex_unitary():
    # create maximally mixed density matrix of dimension 2
    dm = NumericalDensityMatrix.try_maximally_mixed(2)
    # Unitary: Pauli-X
    u = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    out = ComplexQuantumDensityEngine.apply_complex_unitary(dm, u)
    assert out.dim() == 2
    assert_close(out.purity(), 0.5)


def test_diagonal_overlap_fidelity():
    dm_a = NumericalDensityMatrix.from_diagonal_probs(
        [0.8, 0.2], DensityMatrixConfig.default()
    )
    dm_b = NumericalDensityMatrix.from_diagonal_probs(
        [0.2, 0.8], DensityMatrixConfig.default()
    )
    fid = ComplexQuantumDensityEngine.diagonal_overlap_fidelity(dm_a, dm_b)
    # expected: (sqrt(0.8*0.2) + sqrt(0.2*0.8))^2 = (0.4 + 0.4)^2 = 0.64
    assert_close(fid, 0.64)


# =====================================================================
# 6. Streaming Engine Tests
# =====================================================================


def test_streaming_engine_processes_in_parallel():
    lines = ["hello", "world", "streaming", "engine"]

    def solver(s):
        return s.upper()

    result = StreamingEngine.process_stream(lines, 2, solver)
    assert result == ["HELLO", "WORLD", "STREAMING", "ENGINE"]
