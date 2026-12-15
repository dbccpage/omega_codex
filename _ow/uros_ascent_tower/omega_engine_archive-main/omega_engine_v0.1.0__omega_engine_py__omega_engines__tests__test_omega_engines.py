"""Oracle tests for the omega_engines Python port.

Each test mirrors a Rust ``#[test]`` from ``crates/omega_engines/src`` and
asserts the same numeric / structural outcome (tolerance ~1e-9). A port that
passes these is verified faithful.

Source files & ported test counts:
  process_matrix_engine.rs        : 6
  operator_algebra_engine.rs      : 6
  prompt_intake_engine.rs         : 3
  obstruction_runtime.rs          : 9
  cycle_aware.rs                  : 8
  density_from_h1.rs              : 18
  density_diagnostics.rs          : 9
  harmonic_density.rs             : 4  (two_triangles... is #[ignore], omitted)
  cycle_space_projector.rs        : 2
  packed_hermitian.rs             : 2
                          total   : 67
"""

import math

import numpy as np
import pytest


# ---------------------------------------------------------------------------
# fixtures / helpers
# ---------------------------------------------------------------------------


def pauli_x():
    return np.array([[0, 1], [1, 0]], dtype=complex)


def pauli_z():
    return np.array([[1, 0], [0, -1]], dtype=complex)


# ===========================================================================
# process_matrix_engine.rs  (6 tests)
# ===========================================================================
from omega_engines.quantum.process_matrix_engine import (  # noqa: E402
    ChoiMatrix,
    ProcessMatrix,
    LabIoDim,
    CausalMixture,
    CausalOrder,
    QuantumSwitch,
)


def test_pm_choi_unitary_is_trace_preserving():
    choi = ChoiMatrix.unitary(pauli_x())
    assert choi.is_trace_preserving()
    assert choi.trace_preserving_defect() < 1e-10


def test_pm_generalized_born_rule_scores_matching_local_events():
    lab_a = LabIoDim.new(1, 2)
    lab_b = LabIoDim.new(1, 2)
    a0 = ChoiMatrix.from_kraus(1, 2, [np.array([[1.0], [0.0]], dtype=complex)])
    b1 = ChoiMatrix.from_kraus(1, 2, [np.array([[0.0], [1.0]], dtype=complex)])
    b0 = ChoiMatrix.from_kraus(1, 2, [np.array([[1.0], [0.0]], dtype=complex)])

    w = np.kron(a0.choi, b1.choi)
    process = ProcessMatrix.new(w, [lab_a, lab_b])

    matching = process.generalized_born_probability([a0, b1])
    mismatched = process.generalized_born_probability([a0, b0])
    assert abs(matching - 1.0) < 1e-10
    assert mismatched < 1e-10


def test_pm_negative_causal_witness_detects_process():
    lab = LabIoDim.new(1, 2)
    state = np.array([1.0, 0.0], dtype=complex)
    w = np.outer(state, state.conj())
    witness = -w
    process = ProcessMatrix.new(w, [lab])
    assert abs(process.witness_value(witness) + 1.0) < 1e-10
    assert process.violates_witness_constraint(witness)


def test_pm_causal_mixture_validates_fixed_and_probabilistic_order():
    fixed = CausalMixture.fixed(CausalOrder.ABeforeB)
    mixed = CausalMixture.new(0.25, 0.75)
    assert fixed.is_fixed_order()
    assert not mixed.is_fixed_order()
    assert CausalMixture.violates_causal_bound(0.81, 0.75)


def test_pm_quantum_switch_has_order_coherence_for_superposed_control():
    target = np.array([1.0, 0.0], dtype=complex)
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    control = np.array([inv_sqrt2, inv_sqrt2], dtype=complex)
    switched = QuantumSwitch.apply(target, control, pauli_x(), pauli_z())
    coherence = QuantumSwitch.order_coherence(switched, 2)
    assert abs(float(np.sum(np.abs(switched) ** 2)) - 1.0) < 1e-10
    assert abs(coherence - 0.5) < 1e-10


def test_pm_quantum_switch_fixed_control_has_no_order_coherence():
    target = np.array([1.0, 0.0], dtype=complex)
    control = np.array([1.0, 0.0], dtype=complex)
    switched = QuantumSwitch.apply(target, control, pauli_x(), pauli_z())
    coherence = QuantumSwitch.order_coherence(switched, 2)
    assert coherence < 1e-10


# ===========================================================================
# operator_algebra_engine.rs  (6 tests)
# ===========================================================================
from omega_engines.operator_algebra_engine import (  # noqa: E402
    MatrixCStarAlgebra,
    AlgebraicState,
    GnsConstruction,
    FiniteVonNeumannAlgebra,
    ModularFlow,
    matrix_unit,
)
from omega_linear_algebra.density import DensityMatrixCandidate, DensityMatrixConfig  # noqa: E402


def test_oa_matrix_cstar_identity_holds_for_pauli_x():
    algebra = MatrixCStarAlgebra.new(2)
    defect = algebra.cstar_identity_defect(pauli_x())
    assert defect < 1e-10


def test_oa_algebraic_state_expectation_matches_born_rule():
    psi = np.array([1.0, 0.0], dtype=complex)
    state = AlgebraicState.vector_state(psi)
    expectation = state.expectation(pauli_z())
    assert abs(expectation - complex(1.0, 0.0)) < 1e-10
    assert state.is_positive_on_square(pauli_x())


def test_oa_gns_pure_state_on_m2_has_two_dimensional_quotient():
    psi = np.array([1.0, 0.0], dtype=complex)
    state = AlgebraicState.vector_state(psi)
    gns = GnsConstruction.from_state(state)
    assert gns.quotient_dimension() == 2
    assert gns.gram().shape[0] == 4


def test_oa_full_m2_double_commutant_is_closed_factor():
    algebra = FiniteVonNeumannAlgebra.generated_by(2, [pauli_x(), pauli_z()])
    diag = algebra.double_commutant_diagnostic()
    assert diag.generated_dimension == 4
    assert diag.commutant_dimension == 1
    assert diag.double_commutant_dimension == 4
    assert diag.is_double_commutant_closed
    assert algebra.is_factor()


def test_oa_diagonal_algebra_is_abelian_and_not_factor():
    algebra = FiniteVonNeumannAlgebra.generated_by(2, [pauli_z()])
    diag = algebra.double_commutant_diagnostic()
    assert diag.generated_dimension == 2
    assert diag.commutant_dimension == 2
    assert diag.double_commutant_dimension == 2
    assert diag.is_double_commutant_closed
    assert not algebra.is_factor()


def test_oa_modular_flow_rotates_off_diagonal_phase():
    rho = np.array([[0.25, 0.0], [0.0, 0.75]], dtype=complex)
    dm = DensityMatrixCandidate.from_rho(rho).validate(DensityMatrixConfig.default())
    state = AlgebraicState.from_density(dm)
    observable = matrix_unit(2, 0, 1)
    flowed = ModularFlow.diagonal_state_flow(state, observable, 0.7)
    expected_phase = np.exp(1j * 0.7 * math.log(1.0 / 3.0))
    assert abs(flowed[0, 1] - expected_phase) < 1e-10
    assert abs(flowed[1, 0]) < 1e-10


# ===========================================================================
# prompt_intake_engine.rs  (3 tests)
# ===========================================================================
from omega_engines.prompt_intake_engine import PromptIntakeEngine  # noqa: E402


def test_pi_jsonl_record_normalizes_and_rejects_empty_prompt():
    line = r'{"id":"  test_01  ","prompt":"  hello\r\nworld  ","solution":"  ok  "}'
    record = PromptIntakeEngine.parse_jsonl_record(line)
    assert record.id == "test_01"
    assert record.raw_prompt == "hello\nworld"
    assert record.expected_answer == "ok"

    bad = r'{"id":"x","prompt":"   "}'
    with pytest.raises(Exception):
        PromptIntakeEngine.parse_jsonl_record(bad)


def test_pi_csv_record_handles_quoted_commas():
    line = 'row_1,"What, exactly, is this?","answer, here"'
    record = PromptIntakeEngine.parse_csv_record(line)
    assert record.id == "row_1"
    assert record.raw_prompt == "What, exactly, is this?"
    assert record.expected_answer == "answer, here"


def test_pi_csv_record_synthesizes_id_for_blank_id():
    line = ',"prompt only","42"'
    record = PromptIntakeEngine.parse_csv_record(line)
    assert record.id.startswith("prompt_")
    assert record.raw_prompt == "prompt only"
    assert record.expected_answer == "42"


# ===========================================================================
# obstruction_runtime.rs  (9 tests)
# ===========================================================================
from omega_engines.obstruction_engine import (  # noqa: E402
    ObstructionMetrics,
    ObstructionVerdict,
    ObstructionThresholds,
    ScoreWeights,
    ObstructionFunctional,
    CandidateGenerator,
    Candidate,
    OperatorId,
    DefaultObstructionEvaluator,
)
from omega_runtimes.obstruction_runtime import ObstructionRuntime  # noqa: E402


class _ReviewState:
    def __init__(self, label, metrics):
        self.label = label
        self.metrics = metrics


class _StateFunctional(ObstructionFunctional):
    def compute(self, state):
        return state.metrics


class _ReviewGenerator(CandidateGenerator):
    def generate(self, state):
        return [
            Candidate.new(
                _ReviewState("accepted_descent", ObstructionMetrics.new(0.6, 0.2, 0.9)),
                "green.descent",
                "lowers phi_1 while preserving gamma_2 and xi",
            ),
            Candidate.new(
                _ReviewState(
                    "accepted_balanced", ObstructionMetrics.new(0.55, 0.1, 0.95)
                ),
                "green.balanced",
                "best scalar score among accepted candidates",
            ),
            Candidate.new(
                _ReviewState("oscillatory", ObstructionMetrics.new(0.2, 9.0, 0.95)),
                "red.gamma2",
                "should be rejected by stability gate",
            ),
            Candidate.new(
                _ReviewState("incoherent", ObstructionMetrics.new(0.1, 0.1, 0.05)),
                "red.xi",
                "should be rejected by coherence gate",
            ),
        ]


def _evaluator():
    return DefaultObstructionEvaluator.try_new(
        ObstructionThresholds(
            phi_tol=1e-9,
            gamma2_threshold=1.0,
            gamma2_delta_threshold=0.5,
            noether_drift_threshold=0.1,
            xi_threshold=0.25,
        )
    )


def test_or_red_team_verdicts():
    parent = ObstructionMetrics.new(1.0, 0.1, 0.9)
    ev = _evaluator()

    invalid = ObstructionMetrics.new(float("nan"), 0.1, 0.9)
    assert ev.decide(parent, invalid) == ObstructionVerdict.Invalid

    drift = ObstructionMetrics.new(0.5, 0.1, 0.9).with_noether_drift(0.2)
    assert ev.decide(parent, drift) == ObstructionVerdict.Invalid

    incoherent = ObstructionMetrics.new(0.5, 0.1, 0.1)
    assert ev.decide(parent, incoherent) == ObstructionVerdict.Incoherent

    oscillatory = ObstructionMetrics.new(0.5, 2.0, 0.9)
    assert ev.decide(parent, oscillatory) == ObstructionVerdict.Oscillatory

    gamma_delta = ObstructionMetrics.new(0.5, 0.1, 0.9).with_gamma2_delta(0.75)
    assert ev.decide(parent, gamma_delta) == ObstructionVerdict.Oscillatory

    worse_phi = ObstructionMetrics.new(1.1, 0.1, 0.9)
    assert ev.decide(parent, worse_phi) == ObstructionVerdict.Reject


def test_or_blue_team_trace_keeps_provenance_and_selected_transition():
    seed = _ReviewState("root", ObstructionMetrics.new(1.0, 0.1, 0.9))
    weights = ScoreWeights(lambda_gamma=0.5, lambda_xi=0.25)
    runtime = ObstructionRuntime.try_new(
        seed, _StateFunctional(), _evaluator(), _ReviewGenerator(), weights
    )
    step = runtime.step()
    assert len(step.evaluated) == 4
    assert step.selected.candidate.state.label == "accepted_balanced"
    assert runtime.current_state.label == "accepted_balanced"
    assert len(runtime.trace) == 1
    assert step.step_index == 0
    assert any(
        c.candidate.operator_id == OperatorId("red.gamma2")
        and c.verdict == ObstructionVerdict.Oscillatory
        for c in step.evaluated
    )
    assert "best scalar score" in step.selected.candidate.provenance.val


def test_or_invalid_parent_metrics_return_invalid():
    parent = ObstructionMetrics.new(float("nan"), 0.1, 0.9)
    child = ObstructionMetrics.new(0.5, 0.1, 0.9)
    assert _evaluator().decide(parent, child) == ObstructionVerdict.Invalid


def test_or_xi_out_of_range_is_invalid():
    parent = ObstructionMetrics.new(1.0, 0.1, 0.9)
    child = ObstructionMetrics.new(0.5, 0.1, 1.5)
    assert _evaluator().decide(parent, child) == ObstructionVerdict.Invalid


def test_or_negative_obstruction_metric_is_invalid():
    parent = ObstructionMetrics.new(1.0, 0.1, 0.9)
    child = ObstructionMetrics.new(-0.1, 0.1, 0.9)
    assert _evaluator().decide(parent, child) == ObstructionVerdict.Invalid


def test_or_step_index_increments():
    seed = _ReviewState("root", ObstructionMetrics.new(1.0, 0.1, 0.9))
    runtime = ObstructionRuntime.try_new(
        seed,
        _StateFunctional(),
        _evaluator(),
        _ReviewGenerator(),
        ScoreWeights.default(),
    )
    s0 = runtime.step()
    s1 = runtime.step()
    assert s0.step_index == 0
    assert s1.step_index == 1
    assert runtime.step_index == 2


def test_or_evaluator_try_new_rejects_invalid_thresholds():
    thresholds = ObstructionThresholds.default()
    thresholds.xi_threshold = 2.0
    with pytest.raises(Exception):
        DefaultObstructionEvaluator.try_new(thresholds)


def test_or_runtime_try_new_rejects_invalid_weights():
    seed = _ReviewState("root", ObstructionMetrics.new(1.0, 0.1, 0.9))
    weights = ScoreWeights(lambda_gamma=float("nan"), lambda_xi=0.25)
    with pytest.raises(Exception):
        ObstructionRuntime.try_new(
            seed, _StateFunctional(), _evaluator(), _ReviewGenerator(), weights
        )


def test_or_invalid_child_metrics_get_neg_infinity_score():
    class _BadGenerator(CandidateGenerator):
        def generate(self, state):
            return [
                Candidate.new(
                    _ReviewState("bad", ObstructionMetrics.new(float("nan"), 0.1, 0.9)),
                    "bad.metrics",
                    "invalid metric candidate",
                )
            ]

    seed = _ReviewState("root", ObstructionMetrics.new(1.0, 0.1, 0.9))
    runtime = ObstructionRuntime.try_new(
        seed, _StateFunctional(), _evaluator(), _BadGenerator(), ScoreWeights.default()
    )
    step = runtime.step()
    assert step.evaluated[0].verdict == ObstructionVerdict.Invalid
    assert step.evaluated[0].score == float("-inf")


# ===========================================================================
# cycle_aware.rs  (8 tests)
# ===========================================================================
from omega_engines.cycle_aware import (  # noqa: E402
    CycleAwareGenerator,
    CycleAwareConfig,
    CycleCorrectableState,
    XiDiagnosticFunctional,
    XiDiagnostic,
    XiWitness,
    try_compute_xi_witness,
)
from omega_engines.obstruction_engine import OperatorId as _OperatorId  # noqa: E402


class _GraphState(CycleCorrectableState):
    def __init__(self, node_count, edges, edge_values):
        self._node_count = node_count
        self._edges = edges
        self._edge_values = edge_values

    def edge_values(self):
        return self._edge_values

    def edges(self):
        return self._edges

    def node_count(self):
        return self._node_count

    def with_corrected_edges(self, corrected):
        return _GraphState(self._node_count, self._edges, corrected)


def _triangle_state(edge_vals):
    return _GraphState(3, [(0, 1), (1, 2), (2, 0)], edge_vals)


class _MockDiagnostic(XiDiagnosticFunctional):
    def __init__(self, harmonic, xi):
        self.harmonic = harmonic
        self.xi = xi

    def diagnose(self, state):
        witness = try_compute_xi_witness(state.edge_values(), self.harmonic, self.xi, 0)
        return XiDiagnostic(
            harmonic_projection=list(self.harmonic), xi_value=self.xi, witness=witness
        )


def _gradient(alpha):
    return {"type": "GradientStep", "alpha": alpha}


def test_ca_invalid_alpha_produces_no_candidates():
    state = _triangle_state([3.0, 1.0, 2.0])
    gen = CycleAwareGenerator(
        CycleAwareConfig(
            xi_activation_threshold=0.5, top_k_edges=2, strategy=_gradient(float("nan"))
        ),
        _MockDiagnostic([2.0, 2.0, 2.0], 0.3),
    )
    assert gen.generate(state) == []


def test_ca_invalid_state_edge_lengths_produce_no_candidates():
    state = _GraphState(3, [(0, 1), (1, 2), (2, 0)], [1.0])
    gen = CycleAwareGenerator(CycleAwareConfig.default(), _MockDiagnostic([1.0], 0.2))
    assert gen.generate(state) == []


def test_ca_generator_produces_no_candidates_when_xi_high():
    state = _triangle_state([1.0, 1.0, 1.0])
    gen = CycleAwareGenerator(
        CycleAwareConfig(
            xi_activation_threshold=0.5, top_k_edges=3, strategy=_gradient(0.5)
        ),
        _MockDiagnostic([1.0, 1.0, 1.0], 0.95),
    )
    assert gen.generate(state) == []


def test_ca_generator_produces_candidates_when_xi_low():
    state = _triangle_state([3.0, 1.0, 2.0])
    gen = CycleAwareGenerator(
        CycleAwareConfig(
            xi_activation_threshold=0.5, top_k_edges=2, strategy=_gradient(0.5)
        ),
        _MockDiagnostic([2.0, 2.0, 2.0], 0.3),
    )
    candidates = gen.generate(state)
    assert len(candidates) == 3
    assert candidates[0].operator_id == _OperatorId("cycle_aware.bulk_correction")
    assert "corrects 2 worst edges" in candidates[0].provenance.val
    assert candidates[1].operator_id == _OperatorId("cycle_aware.single_edge")
    assert candidates[2].operator_id == _OperatorId("cycle_aware.single_edge")


def test_ca_bulk_correction_moves_state_toward_harmonic():
    state = _triangle_state([4.0, 0.0, 2.0])
    gen = CycleAwareGenerator(
        CycleAwareConfig(
            xi_activation_threshold=0.5, top_k_edges=3, strategy=_gradient(1.0)
        ),
        _MockDiagnostic([2.0, 2.0, 2.0], 0.1),
    )
    candidates = gen.generate(state)
    bulk = candidates[0]
    assert bulk.state.edge_values() == [2.0, 2.0, 2.0]


def test_ca_invalid_diagnostic_produces_no_candidates():
    class _BadDiagnostic(XiDiagnosticFunctional):
        def diagnose(self, state):
            return XiDiagnostic(
                harmonic_projection=[1.0, 1.0, 1.0],
                xi_value=0.2,
                witness=XiWitness([float("nan")], 0.2, 0),
            )

    state = _triangle_state([3.0, 1.0, 2.0])
    gen = CycleAwareGenerator(CycleAwareConfig.default(), _BadDiagnostic())
    assert gen.generate(state) == []


def test_ca_diagnostic_xi_mismatch_produces_no_candidates():
    class _MismatchDiagnostic(XiDiagnosticFunctional):
        def diagnose(self, state):
            witness = try_compute_xi_witness(
                state.edge_values(), [2.0, 2.0, 2.0], 0.9, 3
            )
            return XiDiagnostic(
                harmonic_projection=[2.0, 2.0, 2.0], xi_value=0.2, witness=witness
            )

    state = _triangle_state([3.0, 1.0, 2.0])
    gen = CycleAwareGenerator(CycleAwareConfig.default(), _MismatchDiagnostic())
    assert gen.generate(state) == []


def test_ca_invalid_edge_endpoint_produces_no_candidates():
    state = _GraphState(3, [(0, 99), (1, 2), (2, 0)], [1.0, 1.0, 1.0])
    gen = CycleAwareGenerator(
        CycleAwareConfig.default(), _MockDiagnostic([0.0, 0.0, 0.0], 0.2)
    )
    assert gen.generate(state) == []


# ===========================================================================
# density_from_h1.rs  (18 tests)
# ===========================================================================
from omega_engines.quantum.density_from_h1 import (  # noqa: E402
    edge_sector_decomposition,
    incidence_sector_decomposition,
    rank_one_density_from_residual,
    rank_one_density_from_residual_checked,
    density_from_h1,
    diagonal_density_from_h1,
    density_from_h1_with_phase_witness,
    PhaseWitness,
    PhaseWitnessKind,
)
from omega_linear_algebra.density import DensityMatrixConfig as _DMConfig  # noqa: E402


def test_h1_rank_one_rejection_cliff():
    from omega_linear_algebra.density import H1NormalizationError

    h1 = [1.0 / math.sqrt(2.0), 1.0 / math.sqrt(2.0) + 1e-12]
    tight_cfg = _DMConfig.try_new(1e-13, 1e-12, 1e-12, 1e-12, 1e-12, 1e-12, 1e-12)
    with pytest.raises(H1NormalizationError):
        rank_one_density_from_residual_checked(h1, tight_cfg)


def test_h1_small_phi1_amplification():
    h1 = [1e-13, -1e-13, 2e-13]
    assert edge_sector_decomposition(h1) is None


def test_h1_probability_sum_exact():
    sectors = edge_sector_decomposition([1.0, 2.0, 3.0])
    s = sum(sec.probability for sec in sectors.sectors)
    assert abs(s - 1.0) <= 1e-12


def test_h1_phase_density_norm_preserved():
    witness = PhaseWitness(PhaseWitnessKind.UnitaryRepresentation, [0.0, 0.0])
    h1 = [1.0 / math.sqrt(2.0), 1.0 / math.sqrt(2.0)]
    out = density_from_h1_with_phase_witness(h1, witness)
    assert abs(out.density.trace() - 1.0) <= 1e-12


def test_h1_non_psd_after_kraus_not_detected():
    cfg = _DMConfig.default()
    norm = math.sqrt(2.0)
    h1 = [1.0 / norm, 1.0 / norm]
    rho = density_from_h1(h1).density
    bad = np.array([[10.0, 0.0], [0.0, -10.0]], dtype=complex)
    with pytest.raises(Exception):
        rho.apply_kraus([bad], cfg)


def test_h1_edge_sector_weights_sum_to_phi1():
    sectors = edge_sector_decomposition([2.0, -3.0, 0.0])
    assert abs(sectors.certificate.phi1 - 5.0) < 1e-12
    assert abs(sectors.certificate.sector_weight_sum - 5.0) < 1e-12
    assert sectors.certificate.mass_error < 1e-12


def test_h1_incidence_sectors_conserve_mass():
    edges = [(0, 1), (1, 2)]
    sectors = incidence_sector_decomposition(3, edges, [2.0, -4.0])
    assert abs(sectors.certificate.phi1 - 6.0) < 1e-12
    assert abs(sectors.certificate.sector_weight_sum - 6.0) < 1e-12
    assert sectors.certificate.mass_error < 1e-12


def test_h1_phase_witness_dimension_mismatch_errors():
    witness = PhaseWitness(PhaseWitnessKind.OrientedCycleTransport, [0.0])
    with pytest.raises(ValueError, match="phase witness length"):
        density_from_h1_with_phase_witness([1.0, 2.0], witness)


def test_h1_zero_mass_rejected():
    assert density_from_h1([1e-14, -1e-14]) is None


def test_h1_rank_one_density_rejects_non_unit_norm():
    assert rank_one_density_from_residual([1.0, 1.0 + 1e-9]) is None


def test_h1_sector_probabilities_sum_to_one():
    sectors = edge_sector_decomposition([2.0, -3.0, 0.0])
    s = sum(sec.probability for sec in sectors.sectors)
    assert abs(s - 1.0) <= 1e-12


def test_h1_sector_mass_certificate_stable_under_cancellation():
    h1 = [1e10, -1e10 + 1.0]
    sectors = edge_sector_decomposition(h1)
    phi1 = sectors.certificate.phi1
    s = sectors.certificate.sector_weight_sum
    err = sectors.certificate.mass_error
    assert abs(s - phi1) <= 1e-6
    assert err <= 1e-6


def test_h1_phase_witness_produces_rank_one_density():
    witness = PhaseWitness(PhaseWitnessKind.UnitaryRepresentation, [0.0, math.pi])
    h1 = [1.0, 1.0]
    out = density_from_h1_with_phase_witness(h1, witness)
    assert abs(out.density.purity() - 1.0) <= 1e-12


def test_h1_identity_channel_is_noop():
    cfg = _DMConfig.default()
    norm = math.sqrt(1.0 + 4.0 + 9.0)
    h1 = [1.0 / norm, -2.0 / norm, 3.0 / norm]
    rho = density_from_h1(h1).density
    n = rho.dim()
    identity = np.eye(n, dtype=complex)
    out = rho.apply_kraus([identity], cfg)
    delta = float(np.max(np.abs(rho.rho() - out.rho())))
    assert delta <= 1e-12


def test_h1_cptp_preserves_trace():
    cfg = _DMConfig.default()
    norm = math.sqrt(1.0 + 4.0)
    h1 = [1.0 / norm, 2.0 / norm]
    rho = density_from_h1(h1).density
    k0 = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
    k1 = np.array([[0.0, 0.0], [0.0, 1.0]], dtype=complex)
    out = rho.apply_kraus([k0, k1], cfg)
    assert abs(out.trace() - 1.0) <= 1e-12


def test_h1_diagonal_vs_rank_one_not_equal():
    norm = math.sqrt(1.0 + 4.0)
    h1 = [1.0 / norm, 2.0 / norm]
    rho1 = density_from_h1(h1).density
    rho2 = diagonal_density_from_h1(h1).density
    dist = rho1.trace_distance(rho2)
    assert dist > 1e-6


def test_h1_phase_witness_introduces_coherence():
    witness = PhaseWitness(PhaseWitnessKind.UnitaryRepresentation, [0.0, math.pi / 2.0])
    norm = math.sqrt(2.0)
    h1 = [1.0 / norm, 1.0 / norm]
    phased = density_from_h1_with_phase_witness(h1, witness)
    diag = diagonal_density_from_h1(h1)
    assert phased.density.l1_coherence() > diag.density.l1_coherence() + 1e-12


def test_h1_ill_conditioned_no_nan():
    norm = math.sqrt((1e-12) ** 2 + (1e12) ** 2 + (1e12) ** 2)
    h1_norm = [1e-12 / norm, 1e12 / norm, -1e12 / norm]
    out = density_from_h1(h1_norm)
    assert np.all(np.isfinite(out.density.rho()))
    prob_sum = sum(s.probability for s in out.sectors.sectors)
    assert abs(prob_sum - 1.0) <= 1e-10


# ===========================================================================
# density_diagnostics.rs  (9 tests)
# ===========================================================================
from omega_engines.quantum.density_diagnostics import (
    DensityDiagnostics,
    DensityDiagnosticViolation,
)  # noqa: E402


def _mock_diag():
    return DensityDiagnostics(
        dim=2,
        total_trace=1.0,
        purity=0.5,
        entropy_bits=1.0,
        l1_coherence=0.0,
        diagonal_probs=[("a", 0.5), ("b", 0.5)],
        eigenvalues=[0.5, 0.5],
    )


def test_dd_eigenvalue_sum_matches_trace():
    d = _mock_diag()
    assert abs(sum(d.eigenvalues) - d.total_trace) <= 1e-12
    d.validate()


def test_dd_entropy_matches_spectrum():
    d = _mock_diag()
    expected = sum(-val * math.log2(val) for val in d.eigenvalues if val > 0.0)
    assert abs(expected - d.entropy_bits) <= 1e-10


def test_dd_psd():
    d = _mock_diag()
    assert min(d.eigenvalues) >= -1e-12


def test_dd_diagonal_sum_matches_trace():
    d = _mock_diag()
    assert abs(sum(p for _, p in d.diagonal_probs) - d.total_trace) <= 1e-12


def test_dd_coherence_bound():
    d = _mock_diag()
    assert d.l1_coherence <= (d.dim - 1.0) + 1e-10


def test_dd_entropy_bounds():
    d = _mock_diag()
    assert d.entropy_bits >= -1e-12
    assert d.entropy_bits <= math.log2(d.dim) + 1e-12


def test_dd_rejects_negative_diagonal_probability():
    d = _mock_diag()
    d.diagonal_probs = [("a", -0.1), ("b", 1.1)]
    with pytest.raises(DensityDiagnosticViolation):
        d.validate()


def test_dd_rejects_purity_spectrum_mismatch():
    d = _mock_diag()
    d.purity = 0.75
    with pytest.raises(DensityDiagnosticViolation):
        d.validate()


def test_dd_rejects_nonfinite_eigenvalue():
    d = _mock_diag()
    d.eigenvalues[0] = float("nan")
    with pytest.raises(DensityDiagnosticViolation):
        d.validate()


# ===========================================================================
# harmonic_density.rs  (3 tests; two_triangles... is #[ignore])
# ===========================================================================
from omega_engines.quantum.harmonic_density import harmonic_density  # noqa: E402
from omega_linear_algebra.density import (  # noqa: E402
    NoValidStates,
    NonPhysical,
    DimensionMismatch as _DMMismatch,
)


def test_hd_tree_has_no_harmonic_density():
    edges = [(0, 1), (1, 2), (2, 3)]
    with pytest.raises((NoValidStates, NonPhysical)):
        harmonic_density(edges, 4, 1e-8)


def test_hd_rejects_edge_endpoint_outside_vertex_count():
    edges = [(0, 1), (1, 4)]
    with pytest.raises(_DMMismatch):
        harmonic_density(edges, 3, 1e-8)


def test_hd_single_triangle_rank_one_harmonic_density():
    edges = [(0, 1), (1, 2), (2, 0)]
    rho = harmonic_density(edges, 3, 1e-8)
    assert abs(rho.trace() - 1.0) < 1e-10
    assert abs(rho.purity() - 1.0) < 1e-8
    assert abs(rho.von_neumann_entropy()) < 1e-8


def test_hd_two_independent_cycles_rank_two_density():
    edges = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
    rho = harmonic_density(edges, 6, 1e-8)
    assert abs(rho.trace() - 1.0) < 1e-10
    assert abs(rho.purity() - 0.5) < 1e-5
    assert abs(rho.von_neumann_entropy() - math.log(2.0)) < 1e-5


# ===========================================================================
# cycle_space_projector.rs  (2 tests)
# ===========================================================================
from omega_engines.quantum.cycle_space_projector import compute_harmonic_basis  # noqa: E402
from omega_homology.finite_directed_graph import (
    FiniteDirectedGraph,
    TheoremProvenance,
)  # noqa: E402


def test_csp_harmonic_basis_is_orthogonal_to_incidence():
    edges = [(0, 1), (1, 2), (2, 0)]
    topology = FiniteDirectedGraph(3, edges, TheoremProvenance("test"))
    basis = compute_harmonic_basis(topology)
    d0 = topology.incidence_d0()
    b = np.array([[float(x) for x in row] for row in d0.data], dtype=float)
    # Harmonic forms live in edge-space; B^T @ v == 0 (kernel of B^T).
    for v in basis:
        res = b.T @ v
        assert np.linalg.norm(res) < 1e-10


def test_csp_harmonic_basis_is_orthonormal():
    edges = [(0, 1), (1, 2), (2, 0)]
    topology = FiniteDirectedGraph(3, edges, TheoremProvenance("test"))
    basis = compute_harmonic_basis(topology)
    for i, v1 in enumerate(basis):
        for j, v2 in enumerate(basis):
            dot = float(np.dot(v1, v2))
            if i == j:
                assert abs(dot - 1.0) < 1e-10
            else:
                assert abs(dot) < 1e-10


# ===========================================================================
# packed_hermitian.rs  (2 tests)
# ===========================================================================
from omega_engines.quantum.packed_hermitian import PackedHermitian  # noqa: E402
from omega_linear_algebra.density import NumericalDensityMatrix  # noqa: E402


def test_ph_packed_len():
    assert PackedHermitian.packed_len(3) == 6


def test_ph_from_density_matrix_round_trip():
    dm = NumericalDensityMatrix.try_maximally_mixed(4)
    packed = PackedHermitian.from_density_matrix(dm)
    reconstructed = packed.to_density_matrix()
    assert dm.dim() == reconstructed.dim()
    orig = dm.rho()
    recon = reconstructed.rho()
    for i in range(dm.dim()):
        for j in range(dm.dim()):
            assert abs(orig[i, j].real - recon[i, j].real) < 1e-10
            assert abs(orig[i, j].imag - recon[i, j].imag) < 1e-10
