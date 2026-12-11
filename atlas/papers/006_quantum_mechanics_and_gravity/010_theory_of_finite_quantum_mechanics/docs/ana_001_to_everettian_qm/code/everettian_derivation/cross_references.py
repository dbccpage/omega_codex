"""Verified Rust cross-reference registry mapping stages S0-S5 to code/rust/math and code/rust/sciences/physics."""

from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Tuple


@dataclass(frozen=True)
class RustCrossReference:
    """Reference to an existing Rust module/file and verified symbols on disk."""

    rel_path: str
    symbols: Tuple[str, ...]
    role: str


CROSS_REFERENCES: Dict[str, Tuple[RustCrossReference, ...]] = {
    "S0": (
        RustCrossReference(
            rel_path="code/rust/genesis_tm/genesis_tm.rs",
            symbols=("Mark", "Word", "Srs"),
            role="Inert mark and string-rewriting floor without object-language meaning outside a ruleset",
        ),
        RustCrossReference(
            rel_path="code/rust/math/category_theory/arrow.rs",
            symbols=("Ctx", "St", "Either", "arr"),
            role="Typed disjoint-sum / context floor matching Real0 = PrimitiveDifference (+) Structure",
        ),
    ),
    "S1": (
        RustCrossReference(
            rel_path="code/rust/math/homology/cochain_primitive_difference.rs",
            symbols=("CochainPrimitiveDifference", "cochain_dims"),
            role="Cochain primitive-difference carrier and dimension signature",
        ),
        RustCrossReference(
            rel_path="code/rust/math/homology/coboundary.rs",
            symbols=("CoboundaryMap", "apply"),
            role="Additive coboundary operator d0 telescoping on anchored comparisons",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/verification/report_fiber.rs",
            symbols=("PresentedCarrier", "descend", "phase_blind"),
            role="Report-fiber descent and phase-blind separation checks",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/obstructions/gauge_cochain_complex.rs",
            symbols=("QuantumResidual", "gauge_generator"),
            role="Gauge cochain obstruction and signed residual diagnostics",
        ),
    ),
    "S2": (
        RustCrossReference(
            rel_path="code/rust/math/algebraic_fields/gaussian_identities.rs",
            symbols=("multiply", "norm_is_multiplicative"),
            role="Exact Gaussian integer/rational arithmetic and multiplicative norm",
        ),
        RustCrossReference(
            rel_path="code/rust/math/algebraic_fields/u1_phase_completion.rs",
            symbols=("circle_mul", "affine_cayley"),
            role="Rational unit circle Q(i) and Cayley rotation without transcendental reals",
        ),
        RustCrossReference(
            rel_path="code/rust/math/lie_theory/lie_algebra.rs",
            symbols=("LieAlgebra", "StructureConstants"),
            role="Bracket derivation structure separated from classical symplectic flow",
        ),
        RustCrossReference(
            rel_path="code/rust/math/lie_theory/pauli_symplectic.rs",
            symbols=("Pauli", "hadamard", "phase_gate"),
            role="Discrete symplectic / Pauli mixing primitives",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/foundations/reconstruction/complex_structure_selector.rs",
            symbols=("PairingInvolution", "pairing", "cross_term"),
            role="Quarter-turn involution J^2 = -I and compatible pairing h = g + i g(J.,.)",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/geometry/complex_realification.rs",
            symbols=("realify_operator_with_limits", "realify_density_with_limits"),
            role="Complexification / realification bridge over exact rational carriers",
        ),
    ),
    "S3": (
        RustCrossReference(
            rel_path="code/rust/math/finite_probability/born_ray.rs",
            symbols=("normalize", "born_weights", "Certificate"),
            role="Simplex weight projection pi(c)_i = |c_i|^2",
        ),
        RustCrossReference(
            rel_path="code/rust/math/finite_probability/pfp_phase_blind_fiber.rs",
            symbols=("fiber", "readout", "replay"),
            role="Phase-blind fiber and readout separation",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/foundations/reconstruction/phase_blind_quotient.rs",
            symbols=("phase_blind_projection", "phase_equivalent", "FiberPoint"),
            role="Quotient fiber on weights modulo relative phases",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/foundations/born_rule/power_rule_outcomes.rs",
            symbols=("Context", "power_rule", "ContextDependence"),
            role="Power-law exponent p = 2 conditional selection",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/dynamics/coherent_interference.rs",
            symbols=("interfered_weight", "cross_term", "sorkin_interference"),
            role="Pairwise interference cross term and Sorkin I_3 = 0",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/dynamics/population_shadow.rs",
            symbols=("population_shadow", "composition_defect"),
            role="Mixing non-descent / composition defect on weight shadows",
        ),
    ),
    "S4": (
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/states/tensor_composition/lib.rs",
            symbols=("Q", "G", "q"),
            role="Exact rational / Gaussian tensor composition carrier",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/states/density_matrix.rs",
            symbols=("ExactDensityMatrix", "pure", "maximally_mixed"),
            role="Exact rational density matrices for reduced states",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/states/bipartite_operator.rs",
            symbols=("partial_trace_b", "partial_trace_a"),
            role="Partial trace yielding rho_S = sum c_i c_j* G_{ij} |i><j|",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/channels/stinespring_dilation.rs",
            symbols=("StinespringDilation", "dilate_matrix"),
            role="Exact unitary dilation of Kraus dephasing channels",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/channels/cptp_channels_stinespring.rs",
            symbols=("WeightedStinespring", "from_channel", "isometry"),
            role="CPTP Stinespring isometry verification",
        ),
        RustCrossReference(
            rel_path="code/rust/tests/tfqm_everett/measurement.rs",
            symbols=(
                "dilate_and_trace",
                "partial_trace_matches_kraus_map_on_all_matrix_units",
                "fresh_environments_reduce_coherence_in_three_steps",
            ),
            role="Native Rust TFQM Everett measurement & dephasing dilation test suite",
        ),
    ),
    "S5": (
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/histories/everett.rs",
            symbols=("Branch", "EverettForkingNode", "measure_decoupling_theorem", "sorkin_3slit_i3"),
            role="Everett branching, decoupling, and third-order Sorkin witness",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/histories/relative_state_branching.rs",
            symbols=("RelativeStatePacket", "branch_count"),
            role="Relative-state expansion |i>|E_i>|O_i> and record orthogonality",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/histories/branch_finegraining.rs",
            symbols=("BranchCounting", "FineGrainedBranch", "FineGrainedTree"),
            role="Refinement weight conservation and rational branch-counting boundary",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/histories/decoherence_functional.rs",
            symbols=("HistoryFamilyShape", "certify"),
            role="Decoherence functional and local observable blindness",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/measurement/measurement.rs",
            symbols=("Measurement", "computational_basis"),
            role="POVM / projective measurement prediction map Pred",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/foundations/reconstruction/hilbert_lift_completion.rs",
            symbols=("ExactSeq", "support_size"),
            role="Exact Hilbert-lift sequence completion over finite support",
        ),
        RustCrossReference(
            rel_path="code/rust/math/category_theory/density_matrix_functor.rs",
            symbols=("DensityMatrixFunctorWitness", "RankOneRationalWeight"),
            role="Functorial mapping from rays to rank-one density operators",
        ),
    ),
}


def verify_cross_references(repo_root: Path | None = None) -> Dict[str, int]:
    """Verify every cited Rust file exists on disk and contains all listed symbols."""
    if repo_root is None:
        for parent in Path(__file__).resolve().parents:
            if (parent / "experiments" / "ana_001_to_dynamics").is_dir() and (parent / "code" / "rust").is_dir():
                repo_root = parent
                break
        else:
            raise RuntimeError("repository root not found above this file")
    checked_files = 0
    checked_symbols = 0
    for stage_id, refs in CROSS_REFERENCES.items():
        if not refs:
            raise ValueError(f"stage {stage_id} has empty cross-references")
        for ref in refs:
            target = repo_root / ref.rel_path
            if not target.is_file():
                raise FileNotFoundError(f"{stage_id}: missing Rust cross-reference {target}")
            content = target.read_text(encoding="utf-8")
            checked_files += 1
            for sym in ref.symbols:
                if sym not in content:
                    raise ValueError(f"{stage_id}: symbol {sym!r} not found in {ref.rel_path}")
                checked_symbols += 1
    return {"stages": len(CROSS_REFERENCES), "files": checked_files, "symbols": checked_symbols}
