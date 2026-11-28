"""Unified orchestrator and package exports for the decomposed speculative L1 physics suite.

Runs all five decomposed modules in deterministic order using flattened early-return ROP steps
(avoiding nested lambda type-inference blowup) and audits the exact computed module receipts.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass

from .core import (
    DerivationStep,
    DomainError,
    Err,
    EvidenceKind,
    GateStatus,
    LandauReceipt,
    Ok,
    Result,
    guard_finite_float,
    guard_int,
    guard_nonnegative_float,
    guard_positive_float,
)
from .dimensional_reduction import (
    ALPHA_EM,
    C_SI,
    G_SI,
    H_SI,
    HBAR_SI,
    L_PLANCK,
    M_PLANCK,
    T_PLANCK,
    PlanckScalingReceipt,
    evaluate_planck_scaling,
    landau_dimensional_receipt,
    sweep_kinematic_alpha,
)
from .gauge_selection_rge import (
    CANDIDATE_CATALOG,
    GaugeSelectionReceipt,
    LiebRobinsonLightconeReceipt,
    LieGroupCandidate,
    OneLoopRgeReceipt,
    compute_one_loop_betas,
    evaluate_gauge_structure_selection,
    evaluate_lieb_robinson_lightcone_bound,
    evaluate_two_stage_rge_flow,
    landau_gauge_rge_receipt,
)
from .l1_defect_combinatorics import (
    CombinatorialBornReceipt,
    DoubleSlitWalkReceipt,
    FrustratedRingChshReceipt,
    SubdivisionHealingReceipt,
    TurnBudgetMode,
    count_constrained_overlaps,
    evaluate_double_slit_walk,
    evaluate_frustrated_ring_chsh,
    expand_integer_turn_paths,
    heal_1d_obstruction,
    landau_combinatorics_receipt,
    verify_combinatorial_fourier_born,
)
from .quantum_presheaf import (
    CausalEvent,
    CausalSet,
    CechCohomology,
    CechCoverageStatus,
    CechDefectReport,
    DecoherenceFunctional,
    DensityMatrix,
    OverlapCompatibilityReceipt,
    PresheafMeasureReceipt,
    QuantumPresheaf,
    default_three_path_causal_set,
    enumerate_maximal_chains,
    evaluate_overlap_compatibility,
    landau_presheaf_receipt,
    partial_trace_leading,
    partial_trace_qubits,
    run_presheaf_measure_audit,
    schatten1_trace_distance,
)
from .spectral_rg_stability import (
    ObserverStabilityReceipt,
    RgNormalityReceipt,
    RgRouteComparisonReceipt,
    SpectralRgCommutativityReceipt,
    evaluate_observer_stability,
    evaluate_rg_normality_attractor,
    evaluate_ring_rg_routes_on_section,
    evaluate_spectral_rg_commutativity,
    landau_spectral_rg_receipt,
    normality_error,
    rg_block_coarse_grain,
)
from .transport_holonomy_tiling import (
    EDGE_DEFICIT_N3,
    LOOP_DEFICIT_N3,
    TRANSPORT_AMPLITUDE_N3,
    HolonomyGaugeReceipt,
    ReggeTilingReceipt,
    TransportAmplitudeReceipt,
    evaluate_regge_planar_tiling,
    evaluate_transport_amplitude,
    landau_holonomy_tiling_receipt,
    random_haar_unitary,
    verify_holonomy_and_gauge_invariance,
)


@dataclass(frozen=True, slots=True)
class SpeculativeSuiteReceipt:
    """Aggregate receipt across all five decomposed speculative physics modules."""

    dimensional: PlanckScalingReceipt
    presheaf: PresheafMeasureReceipt
    healing: SubdivisionHealingReceipt
    combinatorial_born: CombinatorialBornReceipt
    double_slit: DoubleSlitWalkReceipt
    chsh: FrustratedRingChshReceipt
    rg_normality: RgNormalityReceipt
    rg_commutativity: SpectralRgCommutativityReceipt
    observer_stability: ObserverStabilityReceipt
    transport_amplitude: TransportAmplitudeReceipt
    holonomy_gauge: HolonomyGaugeReceipt
    regge_tiling: ReggeTilingReceipt
    gauge_selection: GaugeSelectionReceipt
    rge_flow: OneLoopRgeReceipt
    lieb_robinson: LiebRobinsonLightconeReceipt
    landau_receipts: tuple[LandauReceipt, ...]
    all_landau_gates_passed: bool
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SpeculativeSuiteReceipt):
            return False
        return (
            self.dimensional,
            self.presheaf,
            self.healing,
            self.combinatorial_born,
            self.double_slit,
            self.chsh,
            self.rg_normality,
            self.rg_commutativity,
            self.observer_stability,
            self.transport_amplitude,
            self.holonomy_gauge,
            self.regge_tiling,
            self.gauge_selection,
            self.rge_flow,
            self.lieb_robinson,
            self.landau_receipts,
            self.all_landau_gates_passed,
            self.authority_effect,
        ) == (
            other.dimensional,
            other.presheaf,
            other.healing,
            other.combinatorial_born,
            other.double_slit,
            other.chsh,
            other.rg_normality,
            other.rg_commutativity,
            other.observer_stability,
            other.transport_amplitude,
            other.holonomy_gauge,
            other.regge_tiling,
            other.gauge_selection,
            other.rge_flow,
            other.lieb_robinson,
            other.landau_receipts,
            other.all_landau_gates_passed,
            other.authority_effect,
        )


def _run_default_presheaf() -> Result[PresheafMeasureReceipt, DomainError]:
    cs_res = default_three_path_causal_set()
    if isinstance(cs_res, Err):
        return cs_res
    return run_presheaf_measure_audit(cs_res.value)


def _run_stage_group_a() -> Result[
    tuple[
        PlanckScalingReceipt,
        PresheafMeasureReceipt,
        SubdivisionHealingReceipt,
        CombinatorialBornReceipt,
        DoubleSlitWalkReceipt,
    ],
    DomainError,
]:
    r1 = evaluate_planck_scaling()
    if isinstance(r1, Err):
        return r1
    r2 = _run_default_presheaf()
    if isinstance(r2, Err):
        return r2
    r3 = heal_1d_obstruction()
    if isinstance(r3, Err):
        return r3
    r4 = verify_combinatorial_fourier_born()
    if isinstance(r4, Err):
        return r4
    r5 = evaluate_double_slit_walk()
    if isinstance(r5, Err):
        return r5
    return Ok((r1.value, r2.value, r3.value, r4.value, r5.value))


def _run_stage_group_b() -> Result[
    tuple[
        FrustratedRingChshReceipt,
        RgNormalityReceipt,
        SpectralRgCommutativityReceipt,
        ObserverStabilityReceipt,
        TransportAmplitudeReceipt,
    ],
    DomainError,
]:
    r6 = evaluate_frustrated_ring_chsh()
    if isinstance(r6, Err):
        return r6
    r7 = evaluate_rg_normality_attractor()
    if isinstance(r7, Err):
        return r7
    r8 = evaluate_spectral_rg_commutativity()
    if isinstance(r8, Err):
        return r8
    r9 = evaluate_observer_stability()
    if isinstance(r9, Err):
        return r9
    r10 = evaluate_transport_amplitude()
    if isinstance(r10, Err):
        return r10
    return Ok((r6.value, r7.value, r8.value, r9.value, r10.value))


def _run_stage_group_c() -> Result[
    tuple[
        HolonomyGaugeReceipt,
        ReggeTilingReceipt,
        GaugeSelectionReceipt,
        OneLoopRgeReceipt,
        LiebRobinsonLightconeReceipt,
    ],
    DomainError,
]:
    r11 = verify_holonomy_and_gauge_invariance()
    if isinstance(r11, Err):
        return r11
    r12 = evaluate_regge_planar_tiling()
    if isinstance(r12, Err):
        return r12
    r13 = evaluate_gauge_structure_selection()
    if isinstance(r13, Err):
        return r13
    r14 = evaluate_two_stage_rge_flow()
    if isinstance(r14, Err):
        return r14
    r15 = evaluate_lieb_robinson_lightcone_bound()
    if isinstance(r15, Err):
        return r15
    return Ok((r11.value, r12.value, r13.value, r14.value, r15.value))


def run_speculative_suite() -> Result[SpeculativeSuiteReceipt, DomainError]:
    """Execute the full decomposed speculative suite and audit the computed receipts."""
    ga = _run_stage_group_a()
    if isinstance(ga, Err):
        return ga
    gb = _run_stage_group_b()
    if isinstance(gb, Err):
        return gb
    gc = _run_stage_group_c()
    if isinstance(gc, Err):
        return gc

    dim, pre, heal, comb, slit = ga.value
    chsh, rgn, rgc, obs, amp = gb.value
    hol, til, gau, rge, lr = gc.value
    return Ok(
        _build_suite_receipt(
            dim, pre, heal, comb, slit, chsh, rgn, rgc, obs, amp, hol, til, gau, rge, lr
        )
    )


def _build_suite_receipt(
    dim: PlanckScalingReceipt,
    pre: PresheafMeasureReceipt,
    heal: SubdivisionHealingReceipt,
    comb: CombinatorialBornReceipt,
    slit: DoubleSlitWalkReceipt,
    chsh: FrustratedRingChshReceipt,
    rgn: RgNormalityReceipt,
    rgc: SpectralRgCommutativityReceipt,
    obs: ObserverStabilityReceipt,
    amp: TransportAmplitudeReceipt,
    hol: HolonomyGaugeReceipt,
    til: ReggeTilingReceipt,
    gau: GaugeSelectionReceipt,
    rge: OneLoopRgeReceipt,
    lr: LiebRobinsonLightconeReceipt,
) -> SpeculativeSuiteReceipt:
    landau = (
        landau_dimensional_receipt(dim),
        landau_presheaf_receipt(pre),
        landau_combinatorics_receipt(comb),
        landau_spectral_rg_receipt(rgn, obs, rgc),
        landau_holonomy_tiling_receipt(hol, til),
        landau_gauge_rge_receipt(gau, rge, lr),
    )
    return SpeculativeSuiteReceipt(
        dimensional=dim,
        presheaf=pre,
        healing=heal,
        combinatorial_born=comb,
        double_slit=slit,
        chsh=chsh,
        rg_normality=rgn,
        rg_commutativity=rgc,
        observer_stability=obs,
        transport_amplitude=amp,
        holonomy_gauge=hol,
        regge_tiling=til,
        gauge_selection=gau,
        rge_flow=rge,
        lieb_robinson=lr,
        landau_receipts=landau,
        all_landau_gates_passed=all(r.status == "PASS" and r.passed for r in landau),
    )


__all__ = [
    "ALPHA_EM",
    "CANDIDATE_CATALOG",
    "C_SI",
    "CausalEvent",
    "CausalSet",
    "CechCohomology",
    "CechCoverageStatus",
    "CechDefectReport",
    "CombinatorialBornReceipt",
    "DecoherenceFunctional",
    "DensityMatrix",
    "DerivationStep",
    "DomainError",
    "DoubleSlitWalkReceipt",
    "EDGE_DEFICIT_N3",
    "Err",
    "EvidenceKind",
    "FrustratedRingChshReceipt",
    "G_SI",
    "GateStatus",
    "GaugeSelectionReceipt",
    "HBAR_SI",
    "H_SI",
    "HolonomyGaugeReceipt",
    "LOOP_DEFICIT_N3",
    "L_PLANCK",
    "LandauReceipt",
    "LieGroupCandidate",
    "LiebRobinsonLightconeReceipt",
    "M_PLANCK",
    "ObserverStabilityReceipt",
    "Ok",
    "OneLoopRgeReceipt",
    "OverlapCompatibilityReceipt",
    "PlanckScalingReceipt",
    "PresheafMeasureReceipt",
    "QuantumPresheaf",
    "ReggeTilingReceipt",
    "Result",
    "RgNormalityReceipt",
    "RgRouteComparisonReceipt",
    "SpectralRgCommutativityReceipt",
    "SpeculativeSuiteReceipt",
    "SubdivisionHealingReceipt",
    "TRANSPORT_AMPLITUDE_N3",
    "T_PLANCK",
    "TransportAmplitudeReceipt",
    "TurnBudgetMode",
    "compute_one_loop_betas",
    "count_constrained_overlaps",
    "default_three_path_causal_set",
    "enumerate_maximal_chains",
    "evaluate_double_slit_walk",
    "evaluate_frustrated_ring_chsh",
    "evaluate_gauge_structure_selection",
    "evaluate_lieb_robinson_lightcone_bound",
    "evaluate_observer_stability",
    "evaluate_overlap_compatibility",
    "evaluate_planck_scaling",
    "evaluate_regge_planar_tiling",
    "evaluate_rg_normality_attractor",
    "evaluate_ring_rg_routes_on_section",
    "evaluate_spectral_rg_commutativity",
    "evaluate_transport_amplitude",
    "evaluate_two_stage_rge_flow",
    "expand_integer_turn_paths",
    "guard_finite_float",
    "guard_int",
    "guard_nonnegative_float",
    "guard_positive_float",
    "heal_1d_obstruction",
    "landau_combinatorics_receipt",
    "landau_dimensional_receipt",
    "landau_gauge_rge_receipt",
    "landau_holonomy_tiling_receipt",
    "landau_presheaf_receipt",
    "landau_spectral_rg_receipt",
    "normality_error",
    "partial_trace_leading",
    "partial_trace_qubits",
    "random_haar_unitary",
    "rg_block_coarse_grain",
    "run_presheaf_measure_audit",
    "run_speculative_suite",
    "schatten1_trace_distance",
    "sweep_kinematic_alpha",
    "verify_combinatorial_fourier_born",
    "verify_holonomy_and_gauge_invariance",
]
