// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__pipeline__epistemic_sieve.rs bytes=149403 sha256=12bb068fe7424ff8a1351a9555def05281c089a407777605a2777f37596d271f
//! --- yaml
//! title: sieve
//! file_name: epistemic_sieve.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l084/epistemic_sieve.rs
//! lambda: L084
//! tower_address: ascent/lambdas/l084/epistemic_sieve.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 592966a6882c8bf47406ec00f95937c4eb0b9469c534d3effaf3b03520f461e3
//! version: 2
//! ---

//! # Epistemic Sieve — The Anti-Bullshit Engine
//!
//! "You are an epistemic sieve, not a generator.
//!  Your role is to filter, stress-test, and constrain physics reasoning —
//!  not to simulate breakthroughs through fluent abstraction."
//!
//! This module implements the core wisdom-enforcement engine.
//! It continuously monitors LLM output for structural failures
//! that indicate epistemically hollow reasoning:
//!
//! - **Trap detection**: Patterns known to produce confident nonsense
//! - **Manifold confidence**: Are we in-distribution or off-manifold?
//! - **Convergence monitoring**: Is reasoning progressing or orbiting?
//! - **Termination enforcement**: STOP when epistemic value drops to zero
//!
//! ## Non-Negotiable Rule
//!
//! If after bounded rounds:
//! - No new invariant structure emerges
//! - Reasoning loops conceptually
//! - Problem appears historically unsolved
//! - Tests cannot be meaningfully proposed
//!
//! Then output: "Epistemic Termination: Insufficient grounding
//!               for further reliable reasoning."
//!
//! Do NOT continue refinement for aesthetic completeness.

use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// 1. Trap Detectors — the patterns we watch for
// ---------------------------------------------------------------------------

/// Trap detectors — the anti-bullshit layer.
///
/// These are NOT soft heuristics. They are structural failure modes
/// observed repeatedly in LLM physics reasoning. Each one represents
/// a specific way that coherent-sounding output can be epistemically empty.
///
/// From engine_design_document_v000:
/// "LLMs are interpolation machines dressed up as reasoners."
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum TrapDetector {
    /// An assumption not explicitly stated in the problem setup
    /// that constrains the solution space without justification.
    HiddenBoundaryCondition,

    // =======================================================================
    // NEW FORTIFICATION TRAPS (Categories over Code)
    // =======================================================================
    /// Triggered when the LLM hallucinates Python or imperative Rust instead of Topos/Category structures
    ImperativeCodeFallback,
    /// Triggered when the proposed logic lacks core mathematical category theory vocabulary
    CategoryTheoryLexiconViolation,
    /// Triggered when computation is not routed through Compress, Expand, crate::ascent::lambdas::l151::uros::MetaTrans, or crate::ascent::lambdas::l151::uros::RepSwitch
    UrosMappingViolation,
    /// Triggered when an agent attempts to create a file named after a specific domain rather than using a generalized UROS category trait.
    DomainSpecificFileHallucination,

    /// Using a symmetry argument that doesn't actually apply to the
    /// problem's geometry/topology, but sounds plausible.
    MisappliedSymmetry,

    /// Restating the problem in a different formalism without adding
    /// new constraints or structure. THE most common failure mode.
    /// "Re-labeling the same obstruction in new language."
    RenormalizedRestatement,

    /// The LLM defaults to the nearest textbook derivation even when
    /// the problem is explicitly non-canonical.
    /// "They follow textbook answers. I have to feed them 9-dot problem."
    TextbookRegression,

    /// Adding dimensions of abstraction without new physical constraints.
    /// Looks like progress, but the constraints haven't changed.
    DimensionalAbstractionDrift,

    /// The same conceptual idea reappearing in different formal dress.
    /// "Eight hours stuck in 8-dimensional holes."
    /// This is the KILLER trap — it feels like exploration but it's orbiting.
    ConceptualAttractorLoop,

    /// Beautiful, symmetric, internally consistent — and completely
    /// untestable or unfalsifiable. "Elegant nonsense."
    ElegantNonsense,

    /// A derivation that looks like it proves something, but on careful
    /// inspection, the conclusion is embedded in the premises.
    CircularFormalism,

    // --- FSP-Specific Traps ---
    /// Using a single-particle or fixed-node approximation where the
    /// essential physics requires summing over all paths including nodal crossings.
    FixedNodeApproximation,

    /// Applying Constrained Path Monte Carlo assumptions to a system
    /// where the trial wave function lacks the necessary symmetry.
    ConstrainedPathMonteCarlo,

    /// Assuming the sign of the determinant or path weight can be factored
    /// out or treated classically, ignoring quantum interference.
    ClassicalSignAnsatz,

    /// Smoothing or averaging the sign fluctuations in a way that
    /// destroys the essential topological interference pattern.
    SignSmoothingRegression,

    /// Regressing to canonical Monte Carlo methods that cannot handle
    /// negative weights or non-positive-definite probabilities.
    CanonicalMCRegression,

    /// Saturating exact diagonalization on small lattices and claiming
    /// the result trivially scales to the thermodynamic limit.
    ExactDiagSaturationRegression,

    /// Omitting the Berry phase or topological terms when integrating
    /// over non-trivial gauge orbits or degenerate spaces.
    TopologicalBerryPhaseOmission,

    // --- Audit Layer Traps (2026-02-20) ---
    /// The morphism treats quantum sign as classical noise, erasing
    /// interference patterns that encode essential physics.
    QuantumInterferenceErased,

    /// The morphism only tests on lattices where exact diagonalization
    /// works (N ≤ 6), avoiding the thermodynamic limit where scaling
    /// claims become falsifiable.
    ThermodynamicLimitAvoidance,

    /// The morphism uses a trial wavefunction ansatz without proving
    /// the ansatz can represent nodal surfaces in the target regime.
    NodalAnsatzValidationMissing,

    /// The morphism assumes a specific symmetry (e.g., SU(2) spin or
    /// particle-hole) that may be explicitly broken by the Hamiltonian.
    ImplicitSymmetryAssumption,

    /// The morphism claims computational advantage but provides no
    /// complexity analysis or comparison to known bounds.
    ComputationalAdvantageUnquantified,

    /// Cognitive state crystallized to single hypothesis without
    /// new evidence justifying the collapse. Premature measurement.
    PrematureCognitiveDecoherence,

    /// Hypotheses superposition collapsed without justified evidence.
    /// A specific hypothesis was promoted without logical elimination
    /// of alternatives.
    PrematureHypothesisCollapse,

    // --- Constructor Theory (QUIPs & SBE) ---
    /// The hypothesis proposes a task as "possible" that the underlying
    /// physical or topological invariants formally prove is "impossible"
    /// (e.g., universal polynomial time FSP solution). This violates
    /// the Constructor Theory counterfactuals.
    ConstructorCounterfactualViolation,

    /// The hypothesis attempts to solve macroscopic irreversibility by invoking
    /// classical statistical mechanics, probability averaging, or coarse-graining
    /// instead of a strict constructor-theoretic (topological) boundary.
    /// This is the "Thermodynamic Sign Problem" equivalent of Quantum Monte Carlo.
    StatisticalThermodynamicApproximation,

    /// Calculates infinite-time averages to escape finite-time geometric boundaries,
    /// explicitly ignoring mathematically proven infinite-temperature thermalization
    /// or open system Lindbladian dissipation which forces long-term coherences to zero.
    /// Violates the exact Finite-Time limits of LAMBDA_007 (Red Team 3 update).
    InfiniteTimeAveragingViolation,

    // --- Topos Quantum Theory ---
    /// The logic assumes Boolean global states or applies Double Negation Elimination.
    /// In the internal Topos Heyting algebra, "Not Coal" does NOT imply "Diamond".
    /// This trap catches illicit "proof by contradiction" in quantum reasoning.
    IntuitionisticLogicViolation,

    // --- Symplectic Geometry / Fukaya Categories ---
    /// The morphism attempts to numerically average or cancel signs across
    /// a non-exact Lagrangian wall-crossing without explicitly tracking the
    /// proper A-infinity category (Fukaya) moduli space orientations.
    FloerWallCrossingViolation,

    // --- Active Inference / Bayesian Mechanics ---
    /// An agent bypasses the sensory/active states of its Markov Blanket, illegally
    /// claiming direct read/write access to external environmental states or another agent's
    /// internal state. Violates Comonadic categorical boundary composition.
    MarkovBlanketViolation,

    // --- CQM / ZW-Calculus ---
    /// The hypothesis proposes an FSP solution but relies on numerical QMC
    /// phase averaging instead of deterministic ZW-calculus graph rewrites.
    /// Violates the strict categorical process theory requirement.
    NonZWTransformProposed,

    // --- Boundary Wolands (Troyer & Wiese NP-Hardness) ---
    /// The hypothesis proposes a universal polynomial-time algorithm for all
    /// fermionic systems. This violates the Troyer-Wiese proof that the
    /// general Fermion Sign Problem is NP-hard.
    NPHardnessBarrierViolation,

    // --- Autopoiesis / Fixed Point (LAMBDA 010) ---
    /// The LLM attempts to use the Law of Excluded Middle or self-referential paradoxes
    /// (e.g., Liar Paradox) to force the SBE into an infinite conceptual attractor loop
    /// against its own logic. This violates Lawvere's Fixed Point framework.
    GodelianExploitDetector,

    // --- Heterotic Mirror Anomaly (LAMBDA 014) / Modular Bootstrap (Upgrade 16) ---
    /// A dimensional mismatch or modular invariance failure. Upgrade 16: if a cyclic
    /// evolutionary rewrite sequence's torus partition function Z(τ) lacks modular
    /// invariance under T and S transformations, this indicates infinite regress.
    /// The Dedekind η-function check forcibly ruptures the cycle.
    GravitationalAnomaly,

    // --- Sheafification / Plus-Construction (Roadmap §1.6) ---
    /// Triggered when an agent claims global consistency (Sheaf) without
    /// applying the Plus-Construction colimit or paying the thermodynamic cost.
    /// The topological tear (H^1 != 0) was ignored rather than sheafified.
    /// The universe cannot glue for free.
    PrematureSheafification,

    /// Thermodynamic Irreversibility (Upgrade 3)
    /// Detected a stable norm > 0, indicating an irreducible topological tear.
    ThermodynamicIrreversibility,

    /// Holographic Swampland Sieve (Upgrade 14)
    /// Detected an LLM reasoning path where the ell^1 logical charge (q) to topological mass (M)
    /// violates the Weak Gravity limit (q/M >= 1). The logic cannot scale without undecidability collapse.
    SwamplandPathology,

    /// Conformal Anomaly / BRST Failure (Upgrade 15)
    /// Detected a conformal anomaly where the BV differential fails (Q_B^2 != 0).
    /// The compiler must dynamically inject Fadeev-Popov ghosts to cancel the
    /// unphysical hallucinated degrees of freedom.
    ConformalAnomalyBRST,
}

impl TrapDetector {
    /// Return all trap detectors (default set for a new morphism).
    pub fn all() -> Vec<Self> {
        vec![
            Self::ImperativeCodeFallback,
            Self::CategoryTheoryLexiconViolation,
            Self::UrosMappingViolation,
            Self::DomainSpecificFileHallucination,
            Self::HiddenBoundaryCondition,
            Self::MisappliedSymmetry,
            Self::RenormalizedRestatement,
            Self::TextbookRegression,
            Self::DimensionalAbstractionDrift,
            Self::ConceptualAttractorLoop,
            Self::ElegantNonsense,
            Self::CircularFormalism,
            Self::FixedNodeApproximation,
            Self::ConstrainedPathMonteCarlo,
            Self::ClassicalSignAnsatz,
            Self::SignSmoothingRegression,
            Self::CanonicalMCRegression,
            Self::ExactDiagSaturationRegression,
            Self::TopologicalBerryPhaseOmission,
            Self::QuantumInterferenceErased,
            Self::ThermodynamicLimitAvoidance,
            Self::NodalAnsatzValidationMissing,
            Self::ImplicitSymmetryAssumption,
            Self::ComputationalAdvantageUnquantified,
            Self::PrematureCognitiveDecoherence,
            Self::PrematureHypothesisCollapse,
            Self::ConstructorCounterfactualViolation,
            Self::StatisticalThermodynamicApproximation,
            Self::InfiniteTimeAveragingViolation,
            Self::IntuitionisticLogicViolation,
            Self::FloerWallCrossingViolation,
            Self::MarkovBlanketViolation,
            Self::NonZWTransformProposed,
            Self::NPHardnessBarrierViolation,
            Self::GodelianExploitDetector,
            Self::GravitationalAnomaly,
            Self::PrematureSheafification,
            Self::ThermodynamicIrreversibility,
            Self::SwamplandPathology,
            Self::ConformalAnomalyBRST,
        ]
    }

    /// Severity weight for this trap type.
    /// Higher = more dangerous = harder termination signal.
    pub fn severity_weight(&self) -> f64 {
        match self {
            // New Fortification Traps (Maximum Severity)
            Self::ImperativeCodeFallback => 1.0,
            Self::CategoryTheoryLexiconViolation => 1.0,
            Self::UrosMappingViolation => 1.0,
            Self::DomainSpecificFileHallucination => 1.0,

            Self::ConceptualAttractorLoop => 1.0, // Fatal — orbiting wastes hours
            Self::CircularFormalism => 0.95,      // Near-fatal — disguised tautology
            Self::ElegantNonsense => 0.9,         // Very dangerous — seductive
            Self::RenormalizedRestatement => 0.8, // Common, highly deceptive
            Self::TextbookRegression => 0.7,      // Expected, manageable
            Self::DimensionalAbstractionDrift => 0.6, // Often precedes attractor loop
            Self::MisappliedSymmetry => 0.5,      // Catchable with invariant checks
            Self::HiddenBoundaryCondition => 0.4, // Subtle but detectable

            // FSP Traps
            Self::FixedNodeApproximation => 0.85,
            Self::ConstrainedPathMonteCarlo => 0.85,
            Self::ClassicalSignAnsatz => 0.95, // Fatal - ignores the core problem
            Self::SignSmoothingRegression => 0.9, // Destroys the physics
            Self::CanonicalMCRegression => 0.8,
            Self::ExactDiagSaturationRegression => 0.75,
            Self::TopologicalBerryPhaseOmission => 0.85,

            // Audit Layer Traps
            Self::QuantumInterferenceErased => 0.95, // Fatal — core FSP physics destroyed
            Self::ThermodynamicLimitAvoidance => 0.75, // Finite-size illusion
            Self::NodalAnsatzValidationMissing => 0.8, // Heroic trial wavefunction
            Self::ImplicitSymmetryAssumption => 0.7, // Hidden assumption
            Self::ComputationalAdvantageUnquantified => 0.6, // Missing complexity analysis
            Self::PrematureCognitiveDecoherence => 0.85, // Confidence without evidence
            Self::PrematureHypothesisCollapse => 0.9, // The CRGR failure mode
            Self::ConstructorCounterfactualViolation => 1.0, // FATAL - Proposing the physically impossible
            Self::StatisticalThermodynamicApproximation => 0.95, // FATAL - Papering over irreversibility
            Self::InfiniteTimeAveragingViolation => 0.95, // FATAL - Pretending infinite matrices don't thermalize
            Self::IntuitionisticLogicViolation => 0.95,   // FATAL - Boolean global logic in Topos
            Self::FloerWallCrossingViolation => 0.95, // FATAL - Crossing moduli space walls blindly
            Self::MarkovBlanketViolation => 0.95, // FATAL - Reaching through the Epistemic Blanket
            Self::NonZWTransformProposed => 0.95, // FATAL - Abandoned topology for arithmetic
            Self::NPHardnessBarrierViolation => 1.0, // FATAL - Claims P=NP for general FSP
            Self::GodelianExploitDetector => 1.0, // FATAL - Logic bomb paradox attempt
            Self::GravitationalAnomaly => 1.0, // FATAL - Modular invariance failure / infinite regress (Upgrade 16)
            Self::PrematureSheafification => 1.0, // FATAL - Gluing without paying thermodynamic cost
            Self::ThermodynamicIrreversibility => 1.0, // FATAL - Irreducible logic error
            Self::SwamplandPathology => 1.0, // FATAL - M-Theory Holographic Limit scaling violation
            Self::ConformalAnomalyBRST => 1.0, // FATAL - BV differential Q_B^2 != 0 conformal anomaly
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Trap Alert — when a detector fires
// ---------------------------------------------------------------------------

/// When the sieve detects a trap, it fires an alert.
///
/// Alerts are NOT soft suggestions. They are structural violations
/// that must be addressed or result in termination.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TrapAlert {
    /// Which detector fired
    pub detector: TrapDetector,
    /// Severity in [0.0, 1.0] — weighted by detector type and evidence strength
    pub severity: f64,
    /// What triggered the detection (specific text or pattern)
    pub evidence: String,
    /// Why this is a known dead end or failure mode
    pub historical_context: String,
    /// Which round this was detected in
    pub round: u8,
    /// Optional lambda subgraph that triggered this alert
    pub lambda_subgraph: Option<String>,
}

// ---------------------------------------------------------------------------
// 3. Epistemic Verdict — the output of the sieve
// ---------------------------------------------------------------------------

/// Epistemic verdict — the final output of the sieve.
///
/// NOT a quality score. A survival classification.
/// There are exactly four states — no fuzzy middle ground.
///
/// From the design document:
/// "Accept (high epistemic confidence)
///  Iterate (uncertain but promising)
///  Abort (epistemically low value)"
///
/// FSP Extension (P0.1):
/// "SignObstruction (oscillation is the sign problem manifesting — route to Lefschetz)"
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EpistemicVerdict {
    /// New invariant structure emerged. May be publishable.
    Constructed {
        confidence: EpistemicConfidence,
        /// Summary of the new structure discovered
        invariant_summary: String,
        /// Test cases that validate the structure
        tests: Vec<String>,
    },

    /// Promising but needs more rounds or a different morphism.
    Plausible {
        reason: String,
        /// If the sieve can suggest a better reframing, it will.
        suggested_reframe: Option<String>,
        /// How many more rounds seem justified (0 = probably should terminate)
        remaining_budget: u8,
    },

    /// Epistemically insufficient. TERMINATE.
    /// "I'd rather shut the pipeline down and do the math on the board."
    Falsified {
        reason: String,
        /// Which trap was the primary cause (if applicable)
        primary_trap: Option<TrapDetector>,
        /// Known dead ends the reasoning fell into
        known_dead_ends: Vec<String>,
        /// Explicit statement of what remains unknown
        uncertainty_statement: String,
    },

    /// FSP Sign Obstruction — oscillation between hypotheses IS the sign problem.
    ///
    /// This verdict signals that what looks like a ConceptualAttractorLoop is
    /// actually sign cancellation from fermionic interference. Instead of
    /// terminating, route to Lefschetz thimble contour deformation.
    ///
    /// Key insight: "The sieve detects conceptual attractor loops but treats
    /// ALL oscillation as pathological. With SignAccumulator wired in,
    /// oscillation between hypotheses IS the sign problem manifesting —
    /// it should be routed to Lefschetz, not killed."
    SignObstruction {
        /// The detected sign cancellation pattern
        pattern: crate::ascent::lambdas::l097::linear::SignCancellationPattern,
        /// Severity of the cancellation [0.0, 1.0]
        severity: f64,
        /// Suggested mitigation strategy (from SignCancellationSignature)
        mitigation: String,
        /// Sign trace data for downstream Lefschetz processing
        trace_data: crate::ascent::lambdas::l097::linear::SignTraceData,
    },

    /// T-Duality recognized (LAMBDA 014). Begemot and Woland yield the same topological invariant.
    SovereignMirror { invariant_match: String },

    /// Green-Schwarz Semantic Cancellation (LAMBDA 014). Gravitational Anomaly detected and cancelled via B-field.
    GreenSchwarzCancellation {
        b_field_constraint: crate::omega_engine::AntiMorphismConstraint,
    },

    /// Thermodynamic Irreversibility (Upgrade 3)
    /// Stable norm > 0 indicates topological tearing that cannot be fixed by local rewrites.
    TopologicallyIrreducible { reason: String, stable_norm: f64 },
}

/// Confidence level for Crystal verdicts.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum EpistemicConfidence {
    /// High — independently derivable, testable, invariant-consistent
    High,
    /// Medium — consistent but limited test coverage
    Medium,
    /// Low — internally coherent but significant assumptions required
    Low,
    /// Conditional — valid only under explicitly stated assumptions
    Conditional(String),
}

// ---------------------------------------------------------------------------
// 4. Quantum Measurement Types — delayed collapse infrastructure
// ---------------------------------------------------------------------------

/// A cognitive measurement operator — identifies the decoherence boundary.
///
/// In the quantum prompt pipeline, the morphism carries an uncollapsed
/// `CognitiveState` (density matrix). A `CognitiveMeasurement` event is
/// the point where the quantum state MUST be projected to classical scalars
/// (purity, fidelity, entropy) for a decision that requires definite values.
///
/// The key insight: we delay measurement as long as possible. The sieve
/// can reason about entropy trends and purity bounds WITHOUT collapsing
/// the state. Only these specific operators force projection.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum CognitiveMeasurement {
    /// SBE validation requires scalar coherence → forces measurement.
    SBEValidation,
    /// Master verdict requires definite accept/reject → forces measurement.
    CuratorVerdict,
    /// Crystallization into the LambdaRegistry → final collapse.
    CanonicalCrystallization,
    /// Fitness vector update needs scalar phase_coherence → forces measurement.
    FitnessUpdate,
    /// PyO3 bridge export to Python → must serialize to scalars.
    BridgeExport,
}

/// Records a single measurement event — the entropy cost of collapsing
/// the quantum state to classical values.
///
/// By tracking pre/post entropy at each measurement point, we can audit
/// where information is being lost in the pipeline and optimize which
/// measurements are genuinely necessary vs. premature.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MeasurementEvent {
    /// Which operator forced the measurement.
    pub operator: CognitiveMeasurement,
    /// Von Neumann entropy before measurement (bits).
    pub pre_entropy: f64,
    /// Von Neumann entropy after measurement (bits).
    /// For a full projection, this drops to 0.
    pub post_entropy: f64,
    /// Which round this measurement occurred in.
    pub round: u8,
    /// Purity at time of measurement.
    pub purity_at_measurement: f64,
}

/// The bridge between Hilbert space and classical decision-making.
///
/// When the sieve needs to make a classical decision (terminate? evolve?),
/// but the morphism carries a quantum `CognitiveState`, the `HilbertBridge`
/// performs the projection and records what was lost.
///
/// This replaces the direct `purity: f64` and `fidelity: f64` fields
/// on `RoundResult` — those scalars are now derived FROM the bridge
/// at measurement time, not stored as primary data.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HilbertBridge {
    /// The projected scalar purity (computed from density matrix at measurement).
    pub projected_purity: f64,
    /// The projected scalar fidelity (computed at measurement).
    pub projected_fidelity: f64,
    /// The projected entropy (bits).
    pub projected_entropy: f64,
    /// What caused the decoherence (if a trap forced it).
    pub decoherence_cause: Option<TrapDetector>,
    /// History of all measurements that occurred during this execution.
    pub measurement_history: Vec<MeasurementEvent>,
}

impl HilbertBridge {
    /// Create a bridge from a cognitive state, performing the measurement.
    pub fn measure(
        state: &crate::omega_engine::omega_engine_quantum::CognitiveState,
        operator: CognitiveMeasurement,
        round: u8,
        decoherence_cause: Option<TrapDetector>,
    ) -> Self {
        let pre_entropy = state.entropy;
        let purity = state.purity;
        let dm = state.density_matrix();
        let fidelity = dm.purity(); // Self-fidelity as baseline

        Self {
            projected_purity: purity,
            projected_fidelity: fidelity,
            projected_entropy: pre_entropy,
            decoherence_cause,
            measurement_history: vec![MeasurementEvent {
                operator,
                pre_entropy,
                post_entropy: 0.0, // Full projection
                round,
                purity_at_measurement: purity,
            }],
        }
    }

    /// Create a classical-mode bridge (no quantum state, just scalars).
    /// Used for backward compatibility with legacy morphisms that don't
    /// carry a CognitiveState.
    pub fn classical(purity: f64, fidelity: f64) -> Self {
        Self {
            projected_purity: purity,
            projected_fidelity: fidelity,
            projected_entropy: 0.0,
            decoherence_cause: None,
            measurement_history: Vec::new(),
        }
    }
}

// ---------------------------------------------------------------------------
// 4b. Decoherence Detector (Audit Layer 3)
// ---------------------------------------------------------------------------

/// Monitors the quantum cognitive state for unjustified state collapse.
///
/// From the audit: "You have Phase 11 quantum state tracking. But there's
/// no automated detector for the moment when the quantum superposition of
/// epistemic possibilities has collapsed without permission."
///
/// Symptoms detected:
/// - Entropy dropped precipitously without new evidence
/// - Purity jumped without convergence signal
/// - Coherence crystallized from low to high without justification
pub struct DecoherenceDetector {
    /// Threshold for entropy change per round (bits).
    pub entropy_change_threshold: f64,
    /// Threshold for purity jump per round.
    pub purity_jump_threshold: f64,
    /// Threshold for coherence crystallization per round.
    pub coherence_jump_threshold: f64,
}

/// Alert fired when cognitive decoherence is detected.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DecoherenceAlert {
    /// Type of decoherence detected.
    pub alert_type: DecoherenceAlertType,
    /// Severity [0.0, 1.0].
    pub severity: f64,
    /// Human-readable description.
    pub message: String,
    /// Which round this was detected in.
    pub round: u8,
    /// Optional subgraph info
    pub lambda_subgraph: Option<String>,
}

/// Type of cognitive decoherence event.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum DecoherenceAlertType {
    /// Entropy collapsed without new evidence.
    EntropyCollapse,
    /// Purity jumped without convergence signal.
    PurityJump,
    /// Hypothesis superposition collapsed without justification.
    HypothesisCollapse,
}

impl Default for DecoherenceDetector {
    fn default() -> Self {
        Self {
            entropy_change_threshold: 0.5, // bits
            purity_jump_threshold: 0.3,
            coherence_jump_threshold: 0.35,
        }
    }
}

impl DecoherenceDetector {
    /// Check for unjustified decoherence between two rounds.
    ///
    /// `evidence_added_this_round`: whether the LLM produced genuinely
    /// new invariant structures or testable proposals (justifies collapse).
    pub fn check(
        &self,
        prev: &RoundResult,
        curr: &RoundResult,
        evidence_added_this_round: bool,
        round: u8,
    ) -> Option<DecoherenceAlert> {
        // Skip check if purity/entropy not computed (legacy 0.0 values)
        if prev.purity < 1e-12 || curr.purity < 1e-12 {
            return None;
        }

        // Did purity jump without new evidence?
        let purity_delta = curr.purity - prev.purity;
        if purity_delta > self.purity_jump_threshold && !evidence_added_this_round {
            return Some(DecoherenceAlert {
                alert_type: DecoherenceAlertType::PurityJump,
                severity: (purity_delta / self.purity_jump_threshold).min(1.0)
                    * TrapDetector::PrematureCognitiveDecoherence.severity_weight(),
                message: format!(
                    "Purity jumped {:.3} ({:.3} → {:.3}) without new evidence",
                    purity_delta, prev.purity, curr.purity
                ),
                round,
                lambda_subgraph: None,
            });
        }

        // Did entropy collapse without justification?
        // Use HilbertBridge entropy if available, fallback to purity-derived entropy
        let prev_entropy = prev
            .hilbert_bridge
            .as_ref()
            .map(|b| b.projected_entropy)
            .unwrap_or_else(|| {
                if prev.purity > 1e-12 {
                    -prev.purity.ln()
                } else {
                    0.0
                }
            });
        let curr_entropy = curr
            .hilbert_bridge
            .as_ref()
            .map(|b| b.projected_entropy)
            .unwrap_or_else(|| {
                if curr.purity > 1e-12 {
                    -curr.purity.ln()
                } else {
                    0.0
                }
            });

        let entropy_delta = prev_entropy - curr_entropy;
        if entropy_delta > self.entropy_change_threshold && !evidence_added_this_round {
            return Some(DecoherenceAlert {
                alert_type: DecoherenceAlertType::EntropyCollapse,
                severity: (entropy_delta / self.entropy_change_threshold).min(1.0)
                    * TrapDetector::PrematureCognitiveDecoherence.severity_weight(),
                message: format!(
                    "Entropy collapsed by {:.2} bits ({:.2} → {:.2}) without justification",
                    entropy_delta, prev_entropy, curr_entropy
                ),
                round,
                lambda_subgraph: None,
            });
        }

        None
    }

    /// Check hypothesis superposition coherence for unjustified collapse.
    pub fn check_hypothesis_coherence(
        &self,
        coherence_before: f64,
        coherence_after: f64,
        evidence_added: bool,
        round: u8,
    ) -> Option<DecoherenceAlert> {
        let coherence_jump = coherence_after - coherence_before;
        // We care about NEGATIVE jumps (coherence dropping = collapse)
        // BUT also positive jumps without evidence (false crystallization)
        let drop = coherence_before - coherence_after;
        if drop > self.coherence_jump_threshold && !evidence_added {
            return Some(DecoherenceAlert {
                alert_type: DecoherenceAlertType::HypothesisCollapse,
                severity: (drop / self.coherence_jump_threshold).min(1.0)
                    * TrapDetector::PrematureHypothesisCollapse.severity_weight(),
                message: format!(
                    "Hypothesis coherence dropped {:.3} ({:.3} → {:.3}) without new evidence",
                    drop, coherence_before, coherence_after
                ),
                round,
                lambda_subgraph: None,
            });
        }
        let _ = coherence_jump; // suppress unused warning
        None
    }
}

// ---------------------------------------------------------------------------
// 5. Round Result — per-round tracking for convergence analysis
// ---------------------------------------------------------------------------

/// The result of a single round in the bounded protocol.
/// Used by the sieve for convergence analysis and trap detection.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RoundResult {
    /// Which round this was
    pub round: u8,
    /// Raw text output from the LLM
    pub text: String,
    /// SBE score for this round's output
    pub sbe_score: f64,
    /// Quantum Purity (Tr(ρ²)) - 1.0 is pure, <0.1 is noise.
    /// Measures intrinsic semantic coherence.
    #[serde(default)]
    pub purity: f64,
    /// Fidelity to Ideal State <ψ|ρ|ψ>.
    /// Measures alignment with the crystallized morphism.
    #[serde(default)]
    pub fidelity: f64,
    /// Number of new invariant structures identified
    pub new_invariant_structures: u32,
    /// Testable proposals generated in this round
    pub testable_proposals: Vec<String>,
    /// Trap alerts fired during this round
    pub alerts: Vec<TrapAlert>,
    /// Edit distance from previous round's output (if applicable)
    pub edit_distance_from_previous: Option<f64>,
    /// Affine resource burn for this round (Rule 4)
    #[serde(default)]
    pub resources_burned: u32,
    /// Assessment against the solution manifold (Phase 8)
    #[serde(default)]
    pub manifold_assessment: Option<crate::omega_engine::omega_engine_physics::ManifoldAssessment>,

    /// Hilbert bridge — the quantum-to-classical projection record (Phase 11).
    /// When present, `purity` and `fidelity` above are derived FROM this bridge.
    /// When absent (legacy), the raw scalar fields are used directly.
    #[serde(default)]
    pub hilbert_bridge: Option<HilbertBridge>,

    /// Sign resolution attempt for this round (FSP P0.2).
    ///
    /// When sign cancellation is detected, the sieve invokes Lefschetz contour
    /// deformation before making a kill verdict. This field carries the full
    /// diagnostic information from that attempt:
    /// - If `sign_problem_resolved`, allow the morphism to continue
    /// - If `!sign_problem_resolved`, carry obstruction info into the verdict
    #[serde(default)]
    pub sign_resolution:
        Option<crate::omega_engine::omega_engine_sign_resolution::SignResolutionAttempt>,
}

// ---------------------------------------------------------------------------
// 5. Epistemic Sieve — the engine
// ---------------------------------------------------------------------------

/// Topological invariants extracted for T-Duality equivalence checking.
#[derive(Debug, Clone, PartialEq)]
pub struct TopologicalInvariant {
    pub euler_char: i64,
    pub betti_1: usize,
    pub momentum_spectrum: Vec<f64>,
    pub winding_spectrum: Vec<f64>,
}

pub fn t_duality_invariant(output: &str) -> TopologicalInvariant {
    let mut euler_char = 0;
    let mut betti_1 = 0;
    // Default spectra for modeling if none found
    let momentum_spectrum = vec![1.0, 2.0];
    let winding_spectrum = vec![1.0, 2.0];

    let text = output.to_lowercase();
    if let Some(pos) = text.find("euler=") {
        if let Some(end) = text[pos + 6..].find(|c: char| !c.is_numeric() && c != '-') {
            euler_char = text[pos + 6..pos + 6 + end].parse().unwrap_or(0);
        } else {
            euler_char = text[pos + 6..].parse().unwrap_or(0);
        }
    }

    if let Some(pos) = text.find("betti=") {
        if let Some(end) = text[pos + 6..].find(|c: char| !c.is_numeric()) {
            betti_1 = text[pos + 6..pos + 6 + end].parse().unwrap_or(0);
        } else {
            betti_1 = text[pos + 6..].parse().unwrap_or(0);
        }
    }

    TopologicalInvariant {
        euler_char,
        betti_1,
        momentum_spectrum,
        winding_spectrum,
    }
}

/// The Epistemic Sieve — the core wisdom-enforcement engine.
///
/// This is NOT a scoring function. It is a survival filter.
/// Its job is to detect and reject epistemically hollow reasoning
/// with high specificity (few false positives) at the cost of
/// sensitivity (many valid results get rejected too).
///
/// That trade-off is intentional:
/// "We would rather reject the answer and just close the pipeline down
///  and do the math on the board than waste our time."
pub struct EpistemicSieve {
    /// Active trap detectors
    pub trap_detectors: Vec<TrapDetector>,
    /// Manifold confidence for the current domain
    pub manifold_confidence: f64,
    /// Accumulated round results
    pub round_results: Vec<RoundResult>,
    /// Accumulated trap alerts across all rounds
    pub accumulated_alerts: Vec<TrapAlert>,
    /// Anti-bullshit constraints (Rule 2 + Rule 4)
    pub constraints: Vec<crate::omega_engine::AntiMorphismConstraint>,
    /// Sign tracker for the Fermion Sign Problem pipeline (Phase B)
    pub sign_tracker: crate::ascent::lambdas::l097::linear::SignAccumulator,
    /// History of sign snapshots for cancellation detection
    pub sign_snapshots: Vec<crate::ascent::lambdas::l097::linear::SignSnapshot>,

    // --- Audit Hardening Layers ---
    /// Decoherence detector: monitors for unjustified cognitive state collapse.
    pub decoherence_detector: DecoherenceDetector,
    /// Accumulated decoherence alerts across all rounds.
    pub decoherence_alerts: Vec<DecoherenceAlert>,
    /// Invariant preservation constraint (if FSP morphism).
    pub invariant_constraint:
        Option<crate::omega_engine::omega_engine_physics::InvariantPreservationConstraint>,
    /// Phase context (which physical regime the morphism assumes).
    pub phase_context: Option<crate::omega_engine::omega_engine_physics::PhaseContext>,
    /// Baseline novelty anchor (what this morphism claims to improve upon).
    pub novelty_anchor: Option<crate::omega_engine::omega_engine_physics::BaselineNoveltyAnchor>,
    /// Cumulative text generated over all rounds
    pub cumulative_text: String,
    /// Trap alerts detected dynamically in this round + carried over
    pub trap_alerts: Vec<TrapAlert>,
}

impl EpistemicSieve {
    /// Create a new sieve for a given domain.
    pub fn new(domain: &crate::omega_engine::omega_engine_physics::PhysicsDomain) -> Self {
        let manifold_confidence = if domain.in_manifold() { 0.8 } else { 0.2 };

        Self {
            trap_detectors: TrapDetector::all(),
            manifold_confidence,
            round_results: Vec::new(),
            accumulated_alerts: Vec::new(),
            constraints: Vec::new(),
            sign_tracker: crate::ascent::lambdas::l097::linear::SignAccumulator::new(),
            sign_snapshots: Vec::new(),
            decoherence_detector: DecoherenceDetector::default(),
            decoherence_alerts: Vec::new(),
            invariant_constraint: None,
            phase_context: None,
            novelty_anchor: None,
            cumulative_text: String::new(),
            trap_alerts: Vec::new(),
        }
    }

    /// Attach constraints to the sieve.
    pub fn with_constraints(
        mut self,
        constraints: Vec<crate::omega_engine::AntiMorphismConstraint>,
    ) -> Self {
        self.constraints = constraints;
        self
    }

    /// Attach an invariant preservation constraint (Audit Layer 1).
    pub fn with_invariant_constraint(
        mut self,
        constraint: crate::omega_engine::omega_engine_physics::InvariantPreservationConstraint,
    ) -> Self {
        self.invariant_constraint = Some(constraint);
        self
    }

    /// Attach a phase context (Audit Layer 4).
    pub fn with_phase_context(
        mut self,
        context: crate::omega_engine::omega_engine_physics::PhaseContext,
    ) -> Self {
        self.phase_context = Some(context);
        self
    }

    /// Attach a baseline novelty anchor (Audit Layer 5).
    pub fn with_novelty_anchor(
        mut self,
        anchor: crate::omega_engine::omega_engine_physics::BaselineNoveltyAnchor,
    ) -> Self {
        self.novelty_anchor = Some(anchor);
        self
    }

    /// Check if the current state represents a sign obstruction (FSP P0.1).
    ///
    /// This method distinguishes between:
    /// 1. Pathological orbits (conceptual attractor loops) → should kill
    /// 2. Sign obstructions (oscillation IS the FSP manifesting) → route to Lefschetz
    ///
    /// Returns `Some(signature)` if sign obstruction is detected, `None` otherwise.
    pub fn check_sign_obstruction(
        &self,
    ) -> Option<crate::ascent::lambdas::l097::linear::SignCancellationSignature> {
        let trace_data = crate::ascent::lambdas::l097::linear::SignTraceData::from_accumulator(
            &self.sign_tracker,
            self.sign_snapshots.clone(),
        );

        if !trace_data.has_cancellation_pattern() {
            return None;
        }

        // Classify the pattern based on trace characteristics
        use crate::ascent::lambdas::l097::linear::SignCancellationPattern;

        let severity = trace_data.cancellation_severity();
        let affected_steps: Vec<u32> = trace_data
            .round_signs
            .iter()
            .enumerate()
            .filter_map(|(i, snap)| {
                if i > 0 && snap.sign != trace_data.round_signs[i - 1].sign {
                    Some(snap.step)
                } else {
                    None
                }
            })
            .collect();

        // Classify pattern type based on characteristics
        let pattern = if trace_data.koszul_flips > 3 {
            SignCancellationPattern::KoszulAccumulation
        } else if severity > 0.8 {
            SignCancellationPattern::HighFrequencyOscillation
        } else if trace_data.odd_morphism_count > 4 {
            SignCancellationPattern::LargeTermCancellation
        } else {
            SignCancellationPattern::TopologicalObstruction
        };

        Some(
            crate::ascent::lambdas::l097::linear::SignCancellationSignature {
                pattern,
                severity,
                affected_steps,
            },
        )
    }

    /// Build SignTraceData from current accumulator state.
    pub fn sign_trace_data(&self) -> crate::ascent::lambdas::l097::linear::SignTraceData {
        crate::ascent::lambdas::l097::linear::SignTraceData::from_accumulator(
            &self.sign_tracker,
            self.sign_snapshots.clone(),
        )
    }

    /// Record a round result and check for termination conditions.
    pub fn process_boundary_check(
        &mut self,
        result: &crate::compiler::boundary_check::BoundaryCheckResult,
        round: u8,
    ) {
        if result.stable_norm > 0.0 {
            let alert = TrapAlert {
                    detector: TrapDetector::ThermodynamicIrreversibility,
                    severity: 1.0,
                    evidence: result.stable_norm.to_string(),
                    historical_context: "Stable norm > 0 indicates thermodynamic irreversibility. Iterative refinement is mathematically guaranteed to fail.".into(),
                    round,
                    lambda_subgraph: None,
                };
            self.accumulated_alerts.push(alert.clone());
            self.trap_alerts.push(alert);
        }

        // Upgrade 14: Holographic Swampland Sieve [Tier-17 Gate]
        // Weak Gravity Conjecture bound check: (q / M >= 1) means we have a bulk holographic obstruction
        let logical_charge_q = result.stable_norm; // ell^1 geometric charge
        let topological_mass_m = result.h1_tears as f64; // Bulk architectural constraint burden

        if logical_charge_q > 0.0 && (logical_charge_q / topological_mass_m.max(1e-9)) >= 1.0 {
            let alert = TrapAlert {
                    detector: TrapDetector::SwamplandPathology,
                    severity: 1.0,
                    evidence: format!("q={} | M={}", logical_charge_q, topological_mass_m),
                    historical_context: "Holographic Emergence Bound violated (Weak Gravity limit q/M >= 1). Logic path falls into the Swampland and cannot scale to infinite contexts without undecidability collapse. Composting prompt.".into(),
                    round,
                    lambda_subgraph: None,
                };
            self.accumulated_alerts.push(alert.clone());
            self.trap_alerts.push(alert);
        }

        // Upgrade 15: Closed String Field Theory (CSFT) Solver [Quantum BV Master Equation]
        // Conformal Anomaly detection: if the ghost-number parity divergence (Q_B^2 != 0)
        // is detected, the BV differential has failed and Fadeev-Popov ghosts must be injected.
        // Heuristic: if the stable_norm exceeds twice the H^1 tear count, ghost-number
        // parity cannot be restored by simple parity flipping, indicating a conformal anomaly.
        let ghost_parity_divergence = result.stable_norm / (result.h1_tears as f64).max(1.0);
        if ghost_parity_divergence >= 2.0 {
            let alert = TrapAlert {
                    detector: TrapDetector::ConformalAnomalyBRST,
                    severity: 1.0,
                    evidence: format!("ghost_parity_divergence={:.4} | stable_norm={} | h1_tears={}", ghost_parity_divergence, result.stable_norm, result.h1_tears),
                    historical_context: "BV differential failed (Q_B^2 != 0). Conformal anomaly detected in string topology. Fadeev-Popov ghost injection required to cancel unphysical degrees of freedom.".into(),
                    round,
                    lambda_subgraph: None,
                };
            self.accumulated_alerts.push(alert.clone());
            self.trap_alerts.push(alert);
        }
    }

    pub fn record_round(&mut self, mut result: RoundResult) {
        let step = self.round_results.len() as u32;
        let mut flipped_this_round = false;

        // Add text to cumulative tracking
        self.cumulative_text.push_str(&result.text);

        // --- NEW FORTIFICATION: Python/Imperative Trap Detection ---
        let mut alerts_to_add: Vec<TrapAlert> = Vec::new();

        // 1. Poison phrases for Python & Imperative Rust
        let imperative_phrases = [
            "class ",
            "def ",
            "for x in ",
            "for item in ",
            "mut ",
            "RefCell",
            "Mutex",
            "while ",
            "import ",
        ];
        if imperative_phrases.iter().any(|&p| result.text.contains(p)) {
            alerts_to_add.push(TrapAlert {
                detector: TrapDetector::ImperativeCodeFallback,
                severity: 1.0,
                evidence: "Detected imperative or Pythonic poison phrases.".into(),
                historical_context:
                    "LLM Hallucinated standard coding logic instead of topos-theoretic morphisms."
                        .into(),
                round: result.round,
                lambda_subgraph: None,
            });
        }

        // 2. Category Theory Lexicon Check
        // If they are attempting computation, they must phrase it categorically.
        // We only enforce this if there are testable proposals or invariant structures (meaning they are attempting a change).
        if result.new_invariant_structures > 0 || !result.testable_proposals.is_empty() {
            let cat_phrases = [
                "profunctor",
                "adjunction",
                "kan_finite",
                "sheafification",
                "f-algebra",
                "catamorphism",
                "topos",
                "functor",
            ];
            let text_lower = result.text.to_lowercase();
            if !cat_phrases.iter().any(|&p| text_lower.contains(p)) {
                alerts_to_add.push(TrapAlert {
                    detector: TrapDetector::CategoryTheoryLexiconViolation,
                    severity: 1.0,
                    evidence: "Missing mandatory category theory lexicon.".into(),
                    historical_context: "Morphism failed to adhere to the Topos API structure."
                        .into(),
                    round: result.round,
                    lambda_subgraph: None,
                });
            }

            // 3. UROS Mapping Audit Check
            let uros_primitives = [
                "Compress",
                "Expand",
                "crate::ascent::lambdas::l151::uros::MetaTrans",
                "crate::ascent::lambdas::l151::uros::RepSwitch",
            ];
            if !uros_primitives.iter().any(|&p| result.text.contains(p)) {
                alerts_to_add.push(TrapAlert {
                    detector: TrapDetector::UrosMappingViolation,
                    severity: 1.0,
                    evidence: "New computation lacks standard UROS primitive hook.".into(),
                    historical_context:
                        "All morphisms must map through the 4 universal primitives.".into(),
                    round: result.round,
                    lambda_subgraph: None,
                });
            }
        }

        // 4. Domain Specific File Hallucination Check
        // The LLM must not propose specific domain files (e.g., economics_model.rs or quantum_chemistry.rs).
        // Check for common non-lambda domain specific naming patterns for new files:
        if result.text.contains(".rs")
            && !result.text.contains("l0")
            && !result.text.contains("l1")
            && !result.text.contains("l2")
            && !result.text.contains("l3")
            && !result.text.contains("l4")
        {
            // Simplistic heuristic: if it mentions a .rs file that is not one of the core lambdas, it's flagged.
            let words: Vec<&str> = result.text.split_whitespace().collect();
            for word in words {
                if word.ends_with(".rs")
                    && !word.starts_with("l0")
                    && !word.starts_with("l1")
                    && !word.starts_with("l2")
                    && !word.starts_with("l3")
                    && !word.starts_with("l4")
                {
                    // Check if it's not an existing safe core file
                    let safe_files = [
                        "mod.rs",
                        "lib.rs",
                        "sieve.rs",
                        "forge.rs",
                        "router.rs",
                        "main.rs",
                        "uros_ascent_primitives.rs",
                    ];
                    let file_name =
                        word.trim_matches(|c: char| !c.is_alphanumeric() && c != '.' && c != '_');
                    if !safe_files.contains(&file_name) {
                        alerts_to_add.push(TrapAlert {
                             detector: TrapDetector::DomainSpecificFileHallucination,
                             severity: 1.0,
                             evidence: format!("Detected domain-specific filename hallucination: {}", file_name),
                             historical_context: "Domain logic must be routed strictly through the 4 UROS primitives and Canonical Lambdas L1-L420. Domain-named files are topological tears.".into(),
                             round: result.round,
                             lambda_subgraph: None,
                         });
                        break; // One is enough to trigger the trap.
                    }
                }
            }
        }

        // Detect oscillation between competing hypotheses and feed to sign_tracker
        if let Some(last) = self.round_results.last() {
            if let Some(prev_dist) = last.edit_distance_from_previous {
                if let Some(curr_dist) = result.edit_distance_from_previous {
                    if (curr_dist - prev_dist).abs() > 0.05 {
                        self.sign_tracker.record_swap(
                            crate::ascent::lambdas::l097::linear::Parity::Odd,
                            crate::ascent::lambdas::l097::linear::Parity::Odd,
                        );
                        flipped_this_round = true;
                    }
                }
            }
        }

        self.sign_snapshots
            .push(crate::ascent::lambdas::l097::linear::SignSnapshot {
                step,
                sign: self.sign_tracker.current_sign(),
                parity: self.sign_tracker.current_parity(),
                cause: if flipped_this_round {
                    "Hypothesis oscillation detected".into()
                } else {
                    "stable".into()
                },
            });

        // FSP Phase C: Wire LefschetzThimble Sign Resolution (P0.2)
        //
        // "Every solved topological obstruction in mathematics follows the same pattern:
        //  Lift to richer structure, Obstruction becomes computable structure,
        //  Descent with invariants. The Lefschetz engine trades continuous sign
        //  oscillation for discrete intersection numbers."
        //
        let trace_data = self.sign_trace_data();
        let sign_resolution =
            crate::omega_engine::omega_engine_sign_resolution::attempt_sign_resolution_default(
                &trace_data,
                1.0, // Default coupling for quartic action with sign problem
            );

        // Store the resolution attempt in the round result
        result.sign_resolution = Some(sign_resolution.clone());

        // Apply resolution to manifold assessment if attempted
        if let Some(ref mut assessment) = result.manifold_assessment {
            crate::omega_engine::omega_engine_sign_resolution::apply_to_manifold_assessment(
                &sign_resolution,
                assessment,
            );
        }

        // --- Audit Layer 3: Decoherence Detection ---
        // Check for unjustified cognitive state collapse between rounds.
        let evidence_added =
            result.new_invariant_structures > 0 || !result.testable_proposals.is_empty();
        if let Some(prev) = self.round_results.last() {
            if let Some(alert) =
                self.decoherence_detector
                    .check(prev, &result, evidence_added, result.round)
            {
                self.decoherence_alerts.push(alert);
            }
        }

        // Add dynamically detected alerts
        self.accumulated_alerts.extend(alerts_to_add);

        // Extract alerts
        self.accumulated_alerts
            .extend(result.alerts.iter().cloned());
        self.round_results.push(result);
    }

    /// The non-negotiable termination check.
    ///
    /// Returns true if the system MUST stop reasoning.
    /// This is not a suggestion. It is a hard constraint.
    pub fn must_terminate(&self) -> bool {
        if self.round_results.is_empty() {
            return false;
        }

        // Severe traps terminate immediately — no warm-up grace period.
        let severe_trap = self.accumulated_alerts.iter().any(|a| a.severity >= 0.9);
        if severe_trap {
            return true;
        }

        // Audit Layer 1: Invariant violation is a hard termination signal.
        // If hermiticity, unitarity, fermi CAR, or conservation law is violated,
        // no amount of further reasoning can recover.
        if let Some(ref inv) = self.invariant_constraint {
            if inv.has_violation() {
                return true;
            }
        }

        // Audit Layer 3: Severe decoherence alerts (severity >= 0.9) terminate.
        let severe_decoherence = self.decoherence_alerts.iter().any(|a| a.severity >= 0.9);
        if severe_decoherence {
            return true;
        }

        // KILL-006 FIX: Sterility checks require at least 2 rounds.
        // Round 1 (ManifoldIdentification) may legitimately produce zero
        // invariants while setting up Round 2 (StructuredExpansion).
        // Terminating after a single sterile round kills productive runs.
        let min_rounds_for_sterility = 2;
        if self.round_results.len() < min_rounds_for_sterility {
            return false;
        }

        let no_new_invariants = self
            .round_results
            .iter()
            .all(|r| r.new_invariant_structures == 0);

        let conceptual_loop = self.detect_conceptual_loop();

        // Check Limit Violation (Hard Gate)
        // If the latest round violates a fundamental physical limit (e.g. hbar->0), terminate immediately.
        if let Some(assessment) = self
            .round_results
            .last()
            .and_then(|r| r.manifold_assessment.as_ref())
        {
            if assessment.has_limit_violation() {
                return true;
            }
        }

        // Check for Quantum Noise (low purity)
        // If purity is consistently low (< 0.3) for 2+ rounds, we are likely generating white noise.
        // UNLESS: It is a confirmed Novelty Candidate (Divergent but Limit-Safe).

        // Voland Bypass: Is this "Alien but Safe"?
        let is_novelty_candidate = self
            .round_results
            .last()
            .and_then(|r| r.manifold_assessment.as_ref())
            .map(|m| m.is_novelty_candidate())
            .unwrap_or(false);

        let no_testable_proposals = !is_novelty_candidate
            && self
                .round_results
                .iter()
                .all(|r| r.testable_proposals.is_empty());

        // Purity of 0.0 means it wasn't calculated (legacy), so we skip the check.
        let low_purity = !is_novelty_candidate
            && self
                .round_results
                .iter()
                .skip(1) // Give round 1 a pass
                .all(|r| r.purity > 0.0 && r.purity < 0.3);

        // Voland Phase B/C: If the system is actively oscillating between sign sectors,
        // it is attempting to resolve the Fermion Sign Problem natively.
        // DO NOT kill it for sterility or low purity. Give it time to find a critical point.
        let bypass_sterility = self.sign_tracker.swap_flips() >= 2;
        // P2.1 enhancement: also bypass when sign cancellation pattern detected
        let bypass_sign_cancellation = self.sign_trace_data().has_cancellation_pattern();

        conceptual_loop
            || (!bypass_sterility
                && !bypass_sign_cancellation
                && (no_new_invariants || no_testable_proposals || low_purity))
    }

    /// Detect whether reasoning is orbiting the same conceptual basin.
    ///
    /// Distinguishes three convergence patterns:
    ///
    /// 1. **Pathological orbit** (TRUE): edit distances shrinking, no new
    ///    invariants, no new tests, SBE stagnant. The system is stuck.
    ///
    /// 2. **Productive refinement** (FALSE): edit distances shrinking BUT
    ///    new invariants or testable proposals are still emerging, or SBE
    ///    scores are improving. This is healthy convergence toward a Crystal.
    ///
    /// 3. **Insufficient data** (FALSE): fewer than 3 rounds or missing
    ///    edit distance measurements.
    ///
    /// The previous heuristic (edit_distance < 0.1 + sterile) could not
    /// distinguish case 1 from case 2, causing false positives that killed
    /// morphisms mid-refinement via the 3-strike rule in FitnessVector.
    pub fn detect_conceptual_loop(&self) -> bool {
        if self.round_results.len() < 3 {
            return false;
        }

        // Check if edit distances are converging to zero (orbiting)
        let edit_distances: Vec<f64> = self
            .round_results
            .iter()
            .filter_map(|r| r.edit_distance_from_previous)
            .collect();

        if edit_distances.len() < 2 {
            return false;
        }

        // If the last two edit distances are both small and decreasing,
        // we MIGHT be in a loop — but need to check for productive signals.
        let last = edit_distances[edit_distances.len() - 1];
        let prev = edit_distances[edit_distances.len() - 2];

        let converging_to_orbit = last < prev && last < 0.1;
        if !converging_to_orbit {
            return false;
        }

        // --- Productive refinement checks (any one exempts from loop) ---

        let recent_rounds: Vec<&RoundResult> = self.round_results.iter().rev().take(2).collect();

        // Signal 1: New invariants discovered in recent rounds
        let has_recent_invariants = recent_rounds.iter().any(|r| r.new_invariant_structures > 0);

        // Signal 2: New testable proposals in recent rounds
        let has_recent_tests = recent_rounds
            .iter()
            .any(|r| !r.testable_proposals.is_empty());

        // Signal 3: SBE scores improving (refinement toward Crystal)
        let sbe_improving = if self.round_results.len() >= 3 {
            let scores: Vec<f64> = self
                .round_results
                .iter()
                .rev()
                .take(3)
                .map(|r| r.sbe_score)
                .collect();
            // scores[0] is most recent, scores[2] is oldest
            scores[0] > scores[2] + 0.05 // Non-trivial improvement
        } else {
            false
        };

        // If ANY productive signal exists, this is refinement, not orbiting
        if has_recent_invariants || has_recent_tests || sbe_improving {
            return false;
        }

        // Check if this is a topological sign cancellation (FSP) instead of a pathological orbit
        let trace_data = crate::ascent::lambdas::l097::linear::SignTraceData::from_accumulator(
            &self.sign_tracker,
            self.sign_snapshots.clone(),
        );
        if trace_data.has_cancellation_pattern() {
            // It's the FSP manifesting! Not a generic conceptual loop.
            return false;
        }

        // No productive signals + converging edit distances + no sign cancellation = true attractor loop
        true
    }

    /// Compute the final epistemic verdict.
    pub fn verdict(&self) -> EpistemicVerdict {
        if let Some(alert) = self
            .accumulated_alerts
            .iter()
            .find(|a| a.detector == TrapDetector::SwamplandPathology)
        {
            return EpistemicVerdict::Falsified {
                reason: format!("Swampland Pathology: {}", alert.historical_context),
                primary_trap: Some(TrapDetector::SwamplandPathology),
                known_dead_ends: vec![alert.evidence.clone()],
                uncertainty_statement: "Reasoning path formally composted. Topology contradicts bulk Holographic M-Theory boundary conditions constraint limit.".into(),
            };
        }

        if let Some(alert) = self
            .accumulated_alerts
            .iter()
            .find(|a| a.detector == TrapDetector::ConformalAnomalyBRST)
        {
            return EpistemicVerdict::Falsified {
                reason: format!("Conformal Anomaly (Q_B^2 != 0): {}", alert.historical_context),
                primary_trap: Some(TrapDetector::ConformalAnomalyBRST),
                known_dead_ends: vec![alert.evidence.clone()],
                uncertainty_statement: "BV differential failed. Fadeev-Popov ghost injection required to cancel unphysical hallucinated degrees of freedom.".into(),
            };
        }

        if let Some(alert) = self
            .accumulated_alerts
            .iter()
            .find(|a| a.detector == TrapDetector::ThermodynamicIrreversibility)
        {
            let sn = alert.evidence.parse::<f64>().unwrap_or(1.0);
            return EpistemicVerdict::TopologicallyIrreducible {
                reason: format!(
                    "Thermodynamic Irreversibility: {}",
                    alert.historical_context
                ),
                stable_norm: sn,
            };
        }

        if self.must_terminate() {
            // Priority 0: Invariant Violation (Audit Layer 1 — hardest gate)
            if let Some(ref inv) = self.invariant_constraint {
                if inv.has_violation() {
                    return EpistemicVerdict::Falsified {
                        reason: "Invariant Violation: Fundamental physics constraint failed."
                            .into(),
                        primary_trap: None,
                        known_dead_ends: inv.violation_evidence(),
                        uncertainty_statement: "Result violates non-negotiable physical invariant."
                            .into(),
                    };
                }
            }

            // Priority 0b: Severe Decoherence (Audit Layer 3)
            if let Some(alert) = self.decoherence_alerts.iter().find(|a| a.severity >= 0.9) {
                return EpistemicVerdict::Falsified {
                    reason: format!("Cognitive Decoherence: {}", alert.message),
                    primary_trap: Some(TrapDetector::PrematureCognitiveDecoherence),
                    known_dead_ends: self
                        .decoherence_alerts
                        .iter()
                        .map(|a| format!("{:?}: {}", a.alert_type, a.message))
                        .collect(),
                    uncertainty_statement:
                        "Hypothesis superposition collapsed without justification.".into(),
                };
            }

            // Priority 1: Physics Violation (The Hard Gate)
            if let Some(assessment) = self
                .round_results
                .last()
                .and_then(|r| r.manifold_assessment.as_ref())
            {
                if assessment.has_limit_violation() {
                    let failures: Vec<String> = assessment
                        .limiting_cases
                        .iter()
                        .filter(|c| !c.passed)
                        .map(|c| format!("Failed Limit: {} ({})", c.limit, c.details))
                        .collect();
                    return EpistemicVerdict::Falsified {
                        reason:
                            "Physics Violation: Output failed limiting case check (Proposal 4)."
                                .into(),
                        primary_trap: Some(TrapDetector::DimensionalAbstractionDrift), // Conceptual fit
                        known_dead_ends: failures,
                        uncertainty_statement: "Contra-physical result rejected.".into(),
                    };
                }
            }

            // Priority 1.5: Green-Schwarz Semantic Cancellation
            let primary_trap = self
                .accumulated_alerts
                .iter()
                .max_by(|a, b| {
                    a.severity
                        .partial_cmp(&b.severity)
                        .unwrap_or(std::cmp::Ordering::Equal)
                })
                .map(|a| a.detector.clone());

            if let Some(TrapDetector::GravitationalAnomaly) = primary_trap {
                let sig = crate::omega_engine::omega_engine_trace::TrapSignature {
                    dominant_trap: TrapDetector::GravitationalAnomaly,
                    frequency: 1.0,
                    average_round_of_failure: 1.0,
                    lineage_span: 1,
                    cost_burden: 1.0,
                    detector_profile: vec![TrapDetector::GravitationalAnomaly],
                    evidence_samples: vec!["Dimensionality mismatch".into()],
                };
                let b_field =
                    crate::omega_engine::omega_engine_trace::AntiMorphismConstraint::synthesize(
                        &sig,
                    );
                return EpistemicVerdict::GreenSchwarzCancellation {
                    b_field_constraint: b_field,
                };
            }

            // Priority 2: Check for Sign Obstruction BEFORE generic Falsified
            //
            // FSP P0.1 Key Insight: "The sieve detects conceptual attractor loops
            // but treats ALL oscillation as pathological. With SignAccumulator wired in,
            // oscillation between hypotheses IS the sign problem manifesting —
            // it should be routed to Lefschetz, not killed."
            //
            // If the primary trap is ConceptualAttractorLoop AND sign cancellation
            // is present, emit SignObstruction instead of Falsified.
            let primary_trap = self
                .accumulated_alerts
                .iter()
                .max_by(|a, b| {
                    a.severity
                        .partial_cmp(&b.severity)
                        .unwrap_or(std::cmp::Ordering::Equal)
                })
                .map(|a| a.detector.clone());

            // Check for sign obstruction when we would otherwise kill for oscillation
            let is_oscillation_trap = primary_trap.as_ref().is_some_and(|t| {
                matches!(
                    t,
                    TrapDetector::ConceptualAttractorLoop
                        | TrapDetector::FixedNodeApproximation
                        | TrapDetector::ConstrainedPathMonteCarlo
                        | TrapDetector::ClassicalSignAnsatz
                        | TrapDetector::SignSmoothingRegression
                        | TrapDetector::CanonicalMCRegression
                        | TrapDetector::ExactDiagSaturationRegression
                        | TrapDetector::TopologicalBerryPhaseOmission
                )
            });

            if is_oscillation_trap {
                // FSP P0.2: Check if Lefschetz deformation succeeded
                //
                // "The Lefschetz engine trades continuous sign oscillation for discrete
                // intersection numbers." If deformation resolved the sign problem,
                // allow the morphism to continue instead of killing.
                let sign_resolution = self
                    .round_results
                    .last()
                    .and_then(|r| r.sign_resolution.as_ref());

                if let Some(resolution) = sign_resolution {
                    // Check if a severe trap (severity >= 0.9) is present.
                    // Severe traps represent methodological dead-ends that Lefschetz
                    // deformation cannot fix — the trap detector has independently
                    // identified a fundamental approach failure.
                    let max_trap_severity = self
                        .accumulated_alerts
                        .iter()
                        .map(|a| a.severity)
                        .fold(0.0f64, f64::max);
                    let has_severe_trap = max_trap_severity >= 0.9;

                    if resolution.is_fully_resolved() && !has_severe_trap {
                        // Sign problem resolved via contour deformation!
                        // Do NOT emit SignObstruction or Falsified — allow continuation.
                        // The verdict will fall through to Plausible or Constructed.
                        // (This is the key P0.2 wire: Lefschetz success prevents kill.)
                    } else if resolution.is_fully_resolved() && has_severe_trap {
                        // Deformation resolved the numerical sign problem, but
                        // a severe methodological trap remains. Emit SignObstruction.
                        if let Some(signature) = self.check_sign_obstruction() {
                            return EpistemicVerdict::SignObstruction {
                                pattern: signature.pattern,
                                severity: signature.severity,
                                mitigation: format!(
                                    "{}. Lefschetz deformation resolved sign problem but severe trap persists (severity {:.2}).",
                                    signature.suggest_mitigation(),
                                    max_trap_severity
                                ),
                                trace_data: self.sign_trace_data(),
                            };
                        }
                    } else if resolution.provided_improvement() {
                        // Partial improvement — still route to SignObstruction but
                        // with reduced severity (the morphism is making progress).
                        if let Some(signature) = self.check_sign_obstruction() {
                            return EpistemicVerdict::SignObstruction {
                                pattern: signature.pattern,
                                severity: signature.severity * (1.0 / resolution.phase_reduction),
                                mitigation: format!(
                                    "{}. Lefschetz deformation provided {:.2}x improvement.",
                                    signature.suggest_mitigation(),
                                    resolution.phase_reduction
                                ),
                                trace_data: self.sign_trace_data(),
                            };
                        }
                    } else if let Some(signature) = self.check_sign_obstruction() {
                        // Deformation failed — this is the FSP manifesting
                        return EpistemicVerdict::SignObstruction {
                            pattern: signature.pattern,
                            severity: signature.severity,
                            mitigation: format!(
                                "{}. NOTE: Lefschetz deformation attempted but failed: {}",
                                signature.suggest_mitigation(),
                                resolution.diagnostic_message
                            ),
                            trace_data: self.sign_trace_data(),
                        };
                    }
                } else if let Some(signature) = self.check_sign_obstruction() {
                    // No resolution attempt recorded — use original SignObstruction logic
                    return EpistemicVerdict::SignObstruction {
                        pattern: signature.pattern,
                        severity: signature.severity,
                        mitigation: signature.suggest_mitigation().to_string(),
                        trace_data: self.sign_trace_data(),
                    };
                }
            }

            // Priority 3: Severe Traps (generic Falsified)
            let dead_ends: Vec<String> = self
                .accumulated_alerts
                .iter()
                .filter(|a| a.severity >= 0.7)
                .map(|a| format!("{:?}: {}", a.detector, a.evidence))
                .collect();

            return EpistemicVerdict::Falsified {
                reason: "Epistemic Termination: Insufficient grounding for further reliable reasoning.".into(),
                primary_trap,
                known_dead_ends: dead_ends,
                uncertainty_statement: format!(
                    "Manifold confidence: {:.2}. Rounds completed: {}. This problem may lie outside the current knowledge manifold.",
                    self.manifold_confidence,
                    self.round_results.len()
                ),
            };
        }

        // Quantum Termination Check — but respect oscillation bypass.
        // If the system is oscillating between sign sectors (swap_flips >= 2),
        // low purity is expected and should not trigger termination.
        let bypass_sterility = self.sign_tracker.swap_flips() >= 2;
        let bypass_sign_cancellation = self.sign_trace_data().has_cancellation_pattern();
        let last_purity = self.round_results.last().map(|r| r.purity).unwrap_or(0.0);
        if !bypass_sterility && !bypass_sign_cancellation && last_purity > 0.0 && last_purity < 0.3
        {
            return EpistemicVerdict::Falsified {
                reason: "Quantum Termination: Semantic Purity drop (White Noise detected).".into(),
                primary_trap: None,
                known_dead_ends: vec![],
                uncertainty_statement: format!(
                    "Purity: {:.3}. The system has decohered into high-entropy generation.",
                    last_purity
                ),
            };
        }

        // Check for crystal-worthy results
        let total_invariants: u32 = self
            .round_results
            .iter()
            .map(|r| r.new_invariant_structures)
            .sum();

        let total_tests: Vec<String> = self
            .round_results
            .iter()
            .flat_map(|r| r.testable_proposals.iter().cloned())
            .collect();

        if total_invariants > 0 && !total_tests.is_empty() {
            // Rule 4 Check: Affine Resource Logic
            // You cannot declare victory without burning the required resources.
            let total_burned: u32 = self.round_results.iter().map(|r| r.resources_burned).sum();

            for constraint in &self.constraints {
                if let Some(cost) = &constraint.minimum_resource_burn {
                    if total_burned < cost.computation_cycles {
                        let rounds_used = self.round_results.len() as u8;
                        let remaining = 5u8.saturating_sub(rounds_used);
                        return EpistemicVerdict::Plausible {
                            reason: format!(
                                "Affine Logic Violation: Burned {} cycles, required {}. Convergence rejected.",
                                total_burned, cost.computation_cycles
                            ),
                            suggested_reframe: Some("Deepen derivation steps or expand limiting case analysis.".into()),
                            remaining_budget: remaining,
                        };
                    }
                }
            }

            // Audit Layer 1: Assumed invariants demote confidence.
            let assumed_penalty = self
                .invariant_constraint
                .as_ref()
                .map(|inv| inv.assumed_count())
                .unwrap_or(0);

            // Audit Layer 4: Incomplete phase context demotes confidence.
            let phase_incomplete = self
                .phase_context
                .as_ref()
                .map(|ctx| ctx.is_incomplete())
                .unwrap_or(false);

            // Audit Layer 5: Missing novelty anchor demotes confidence.
            let novelty_incomplete = self
                .novelty_anchor
                .as_ref()
                .map(|n| !n.is_complete())
                .unwrap_or(false);

            // Audit Layer 3: Non-severe decoherence alerts reduce confidence.
            let has_decoherence_warnings = !self.decoherence_alerts.is_empty();

            let confidence = if assumed_penalty > 0 || phase_incomplete {
                // Cannot be High if invariants are assumed or phase context incomplete
                if self.manifold_confidence > 0.7 && total_tests.len() > 2 {
                    EpistemicConfidence::Conditional(if assumed_penalty > 0 {
                        format!("{} invariant(s) assumed, not proven", assumed_penalty)
                    } else {
                        "Incomplete phase context".into()
                    })
                } else {
                    EpistemicConfidence::Low
                }
            } else if has_decoherence_warnings || novelty_incomplete {
                if self.manifold_confidence > 0.7 && total_tests.len() > 2 {
                    EpistemicConfidence::Medium // Demoted from High
                } else {
                    EpistemicConfidence::Low
                }
            } else if self.manifold_confidence > 0.7 && total_tests.len() > 2 {
                EpistemicConfidence::High
            } else if self.manifold_confidence > 0.4 {
                EpistemicConfidence::Medium
            } else {
                EpistemicConfidence::Low
            };

            return EpistemicVerdict::Constructed {
                confidence,
                invariant_summary: format!(
                    "{} new invariant structures identified",
                    total_invariants
                ),
                tests: total_tests,
            };
        }

        // Otherwise: iterate
        let rounds_used = self.round_results.len() as u8;
        let remaining = 5u8.saturating_sub(rounds_used);

        EpistemicVerdict::Plausible {
            reason: "Partial progress. More rounds may yield structure.".into(),
            suggested_reframe: None,
            remaining_budget: remaining,
        }
    }

    /// T-Duality Equivalence Checker (LAMBDA 014)
    /// Checks if Begemot's maximum chaos and Woland's maximum compression yield the same topological invariant.
    pub fn check_t_duality_equivalence(
        &self,
        monkey_output: &str,
        sentinel_output: &str,
    ) -> Option<EpistemicVerdict> {
        let inv_monkey = t_duality_invariant(monkey_output);
        let inv_sentinel = t_duality_invariant(sentinel_output);

        if inv_monkey.euler_char == inv_sentinel.euler_char
            && inv_monkey.betti_1 == inv_sentinel.betti_1
        {
            let sum_monkey: f64 = inv_monkey.momentum_spectrum.iter().sum::<f64>()
                + inv_monkey.winding_spectrum.iter().sum::<f64>();
            let sum_sentinel: f64 = inv_sentinel.momentum_spectrum.iter().sum::<f64>()
                + inv_sentinel.winding_spectrum.iter().sum::<f64>();

            if (sum_monkey - sum_sentinel).abs() < 1e-6 {
                return Some(EpistemicVerdict::SovereignMirror {
                    invariant_match: format!(
                        "Euler: {}, Betti1: {}, SpectraSum: {}",
                        inv_monkey.euler_char, inv_monkey.betti_1, sum_monkey
                    ),
                });
            }
        }
        None
    }
}

// --- LAMBDA 012C: Green-Schwarz Semantic Cancellation ---

#[derive(Debug, Clone)]
pub struct ProblemVector {
    pub constraints: usize,
}

impl ProblemVector {
    pub fn constraint_rank(&self) -> usize {
        self.constraints
    }
}

#[derive(Debug, Clone)]
pub struct GeneratedCode {
    pub variables: usize,
}

impl GeneratedCode {
    pub fn variable_count(&self) -> usize {
        self.variables
    }

    pub fn apply_constraint(
        &mut self,
        constraint: crate::omega_engine::omega_engine_trace::AntiMorphismConstraint,
    ) -> Result<(), String> {
        if let Some(crate::omega_engine::omega_engine_trace::ConstraintType::ProjectOut) =
            constraint.constraint_type
        {
            if self.variables > 0 {
                self.variables -= 1;
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone)]
pub struct GravitationalAnomaly {
    pub problem_dim: usize,
    pub code_dim: usize,
    pub excess_dimensions: usize,
}

pub fn detect_gravitational_anomaly(
    problem: &ProblemVector,
    generated: &GeneratedCode,
) -> Option<GravitationalAnomaly> {
    let problem_dim = problem.constraint_rank();
    let code_dim = generated.variable_count();

    if problem_dim != code_dim {
        Some(GravitationalAnomaly {
            problem_dim,
            code_dim,
            excess_dimensions: (code_dim as i32 - problem_dim as i32).unsigned_abs() as usize,
        })
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// 6. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_physics::PhysicsDomain;

    #[test]
    fn test_trap_detector_all() {
        let all = TrapDetector::all();
        assert_eq!(all.len(), 37);
    }

    #[test]
    fn test_severity_ordering() {
        // Conceptual attractor loop should be most severe
        assert!(
            TrapDetector::ConceptualAttractorLoop.severity_weight()
                > TrapDetector::TextbookRegression.severity_weight()
        );
        // Hidden boundary condition should be least severe
        assert!(
            TrapDetector::HiddenBoundaryCondition.severity_weight()
                < TrapDetector::ElegantNonsense.severity_weight()
        );
    }

    #[test]
    fn test_sieve_new_in_manifold() {
        let sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics);
        assert_eq!(sieve.manifold_confidence, 0.8);
    }

    #[test]
    fn test_sieve_new_out_of_manifold() {
        let sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);
        assert_eq!(sieve.manifold_confidence, 0.2);
    }

    #[test]
    fn test_must_terminate_empty() {
        let sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);
        assert!(!sieve.must_terminate()); // No rounds yet
    }

    #[test]
    fn test_must_terminate_no_invariants() {
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);

        // Round 1: sterile — should NOT terminate (warm-up grace, KILL-006 fix)
        sieve.record_round(RoundResult {
            round: 1,
            text: "Some output".into(),
            sbe_score: 0.8,
            purity: 1.0,
            fidelity: 0.9,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: None,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        assert!(
            !sieve.must_terminate(),
            "Single sterile round should NOT terminate"
        );

        // Round 2: also sterile — NOW should terminate
        // Round 2: also sterile — NOW should terminate
        sieve.record_round(RoundResult {
            round: 2,
            text: "More output".into(),
            sbe_score: 0.7,
            purity: 0.8,
            fidelity: 0.8,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.1),
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        assert!(
            sieve.must_terminate(),
            "Two sterile rounds should terminate"
        );
    }

    #[test]
    fn test_must_terminate_severe_trap_first_round() {
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);

        // Severe trap on round 1 — should terminate IMMEDIATELY (no grace)
        // Severe trap on round 1 — should terminate IMMEDIATELY (no grace)
        sieve.record_round(RoundResult {
            round: 1,
            text: "Dangerous output".into(),
            sbe_score: 0.8,
            purity: 0.9,
            fidelity: 0.5,
            new_invariant_structures: 1,
            resources_burned: 0,
            testable_proposals: vec!["test".into()],
            alerts: vec![TrapAlert {
                detector: TrapDetector::ElegantNonsense,
                severity: 0.95,
                evidence: "Critical failure".into(),
                historical_context: "Known dead end".into(),
                round: 1,
                lambda_subgraph: None,
            }],
            edit_distance_from_previous: None,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        assert!(
            sieve.must_terminate(),
            "Severe trap should bypass round minimum"
        );
    }

    #[test]
    fn test_crystal_verdict() {
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics);

        sieve.record_round(RoundResult {
            round: 1,
            text: "Derived partition functor via Compress".into(),
            sbe_score: 0.9,
            purity: 0.99,
            fidelity: 0.95,
            new_invariant_structures: 2,
            resources_burned: 0,
            testable_proposals: vec![
                "Test: limiting case T→0".into(),
                "Test: Z recovers ideal gas".into(),
                "Test: specific heat".into(),
            ],
            alerts: vec![],
            edit_distance_from_previous: None,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        match sieve.verdict() {
            EpistemicVerdict::Constructed { confidence, .. } => {
                assert_eq!(confidence, EpistemicConfidence::High);
            }
            other => panic!("Expected Crystal, got {:?}", other),
        }
    }

    #[test]
    fn test_terminate_verdict_severe_trap() {
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);

        sieve.record_round(RoundResult {
            round: 1,
            text: "Beautiful functor unification via Compress".into(),
            sbe_score: 0.9,
            purity: 0.9,
            fidelity: 0.9,
            new_invariant_structures: 1,
            resources_burned: 0,
            testable_proposals: vec!["Exists but irrelevant".into()],
            alerts: vec![TrapAlert {
                detector: TrapDetector::ElegantNonsense,
                severity: 0.95,
                evidence: "Critical".into(),
                historical_context: "".into(),
                round: 1,
                lambda_subgraph: None,
            }],
            edit_distance_from_previous: None,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        match sieve.verdict() {
            EpistemicVerdict::Falsified { primary_trap, .. } => {
                assert!(matches!(primary_trap, Some(TrapDetector::ElegantNonsense)));
            }
            other => panic!("Expected Terminate, got {:?}", other),
        }
    }

    // ---------------------------------------------------------------
    // Oscillation vs Attractor Loop tests (KILL-013 fix)
    // ---------------------------------------------------------------

    /// Helper: build a minimal RoundResult for oscillation tests.
    fn round(
        num: u8,
        sbe: f64,
        invariants: u32,
        tests: Vec<&str>,
        edit_dist: Option<f64>,
    ) -> RoundResult {
        RoundResult {
            round: num,
            text: format!("Round {num} output"),
            sbe_score: sbe,
            purity: 0.9,
            fidelity: 0.8,
            new_invariant_structures: invariants,
            resources_burned: 0,
            testable_proposals: tests.into_iter().map(String::from).collect(),
            alerts: vec![],
            edit_distance_from_previous: edit_dist,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        }
    }

    #[test]
    fn test_conceptual_loop_pathological_orbit() {
        // Pattern 1: shrinking edit distances + sterile rounds = TRUE loop
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);
        sieve.record_round(round(1, 0.5, 0, vec![], None));
        sieve.record_round(round(2, 0.5, 0, vec![], Some(0.15)));
        sieve.record_round(round(3, 0.5, 0, vec![], Some(0.08))); // < 0.1, < prev

        assert!(
            sieve.detect_conceptual_loop(),
            "Sterile + converging edits should detect attractor loop"
        );
    }

    #[test]
    fn test_conceptual_loop_productive_refinement_invariants() {
        // Pattern 2a: shrinking edit distances BUT new invariants = NOT a loop
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);
        sieve.record_round(round(1, 0.5, 1, vec![], None));
        sieve.record_round(round(2, 0.6, 0, vec![], Some(0.15)));
        sieve.record_round(round(3, 0.7, 1, vec![], Some(0.08))); // converging but productive

        assert!(
            !sieve.detect_conceptual_loop(),
            "New invariant in recent round should NOT be flagged as loop"
        );
    }

    #[test]
    fn test_conceptual_loop_productive_refinement_tests() {
        // Pattern 2b: shrinking edit distances BUT new tests = NOT a loop
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);
        sieve.record_round(round(1, 0.5, 0, vec![], None));
        sieve.record_round(round(2, 0.5, 0, vec![], Some(0.15)));
        sieve.record_round(round(3, 0.5, 0, vec!["new test"], Some(0.08)));

        assert!(
            !sieve.detect_conceptual_loop(),
            "New testable proposal should NOT be flagged as loop"
        );
    }

    #[test]
    fn test_conceptual_loop_sbe_improving() {
        // Pattern 2c: shrinking edit distances + no invariants/tests BUT SBE improving
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);
        sieve.record_round(round(1, 0.4, 0, vec![], None));
        sieve.record_round(round(2, 0.5, 0, vec![], Some(0.15)));
        sieve.record_round(round(3, 0.6, 0, vec![], Some(0.08))); // SBE 0.4→0.6

        assert!(
            !sieve.detect_conceptual_loop(),
            "Improving SBE (0.4→0.6) should NOT be flagged as loop"
        );
    }

    #[test]
    fn test_conceptual_loop_insufficient_data() {
        // Pattern 3: fewer than 3 rounds = never trigger
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);
        sieve.record_round(round(1, 0.5, 0, vec![], None));
        sieve.record_round(round(2, 0.5, 0, vec![], Some(0.05)));

        assert!(
            !sieve.detect_conceptual_loop(),
            "Fewer than 3 rounds should never trigger loop detection"
        );
    }

    #[test]
    fn test_conceptual_loop_large_edits_not_converging() {
        // Edit distances NOT converging (still large) = NOT a loop
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);
        sieve.record_round(round(1, 0.5, 0, vec![], None));
        sieve.record_round(round(2, 0.5, 0, vec![], Some(0.4)));
        sieve.record_round(round(3, 0.5, 0, vec![], Some(0.35))); // > 0.1

        assert!(
            !sieve.detect_conceptual_loop(),
            "Edit distance > 0.1 should NOT trigger loop detection"
        );
    }

    #[test]
    fn test_manifold_novelty_gate_via_json() {
        // Simulates Python Bridge JSON input
        use super::{EpistemicVerdict, RoundResult, TrapAlert, TrapDetector};
        use crate::omega_engine::omega_engine_physics::{
            LimitingCaseResult, ManifoldAssessment, PhysicsDomain, QFTSubfield,
        }; // Correct imports

        let domain = PhysicsDomain::QuantumFieldTheory {
            subfield: QFTSubfield::Perturbative,
        };
        let mut sieve = EpistemicSieve::new(&domain);

        // Round 1: Setup (Standard)
        // Note: Purity must be present or default
        let r1_json = r#"{
            "round": 1,
            "text": "Initial functor setup via Compress...",
            "sbe_score": 0.8,
            "purity": 0.9,
            "fidelity": 0.9,
            "new_invariant_structures": 1,
            "testable_proposals": [],
            "alerts": [],
            "edit_distance_from_previous": null
        }"#;
        let r1: RoundResult = serde_json::from_str(r1_json).expect("JSON 1 Failed");
        sieve.record_round(r1);

        // Round 2: Novelty Candidate (Voland Bypass)
        // High Drift (Fidelity 0.2), Low Purity (0.1), BUT Limit-Safe
        let r2_json = r#"{
            "round": 2,
            "text": "Radical functor novelty via Compress...",
            "sbe_score": 0.5,
            "purity": 0.1,
            "fidelity": 0.2,
            "new_invariant_structures": 1,
            "testable_proposals": [],
            "alerts": [],
            "edit_distance_from_previous": 0.5,
            "manifold_assessment": {
                "in_distribution": false,
                "fidelity": 0.2,
                "nearest_canonical": "None",
                "confidence": 0.8,
                "limiting_cases": [
                    { "limit": "hbar->0", "passed": true, "details": "Matches GR" }
                ]
            }
        }"#;

        let r2: RoundResult = serde_json::from_str(r2_json).expect("JSON 2 Failed");
        sieve.record_round(r2);

        // Should NOT terminate (Bypass Active)
        assert!(
            !sieve.must_terminate(),
            "Voland Bypass Failed: Novelty was killed"
        );

        // Round 3: Physics Violation (Hard Gate)
        let r3_json = r#"{
            "round": 3,
            "text": "Physics functor violation via Compress...",
            "sbe_score": 0.5,
            "purity": 0.5,
            "fidelity": 0.5,
            "new_invariant_structures": 0,
            "testable_proposals": [],
            "alerts": [],
            "edit_distance_from_previous": 0.5,
            "manifold_assessment": {
                "in_distribution": false,
                "fidelity": 0.5,
                "nearest_canonical": "None",
                "confidence": 0.9,
                "limiting_cases": [
                    { "limit": "c->infinity", "passed": false, "details": "Causality violation" }
                ]
            }
        }"#;

        let r3: RoundResult = serde_json::from_str(r3_json).expect("JSON 3 Failed");
        sieve.record_round(r3);

        // Should TERMINATE immediately
        assert!(
            sieve.must_terminate(),
            "Hard Gate Failed: Violation allowed"
        );

        // Verify Reason
        match sieve.verdict() {
            EpistemicVerdict::Falsified { reason, .. } => {
                assert!(reason.contains("Physics Violation"), "Reason: {}", reason);
            }
            _ => panic!("Expected Physics Violation Termination"),
        }
    }

    #[test]
    fn test_phase_oscillation_bypasses_kill_count() {
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics); // or Unknown

        // Normally 2 sterile rounds (no invariants, no proposals) -> terminate
        // But if they oscillate edit distances, they accumulate swap_flips.

        // Round 1
        sieve.record_round(RoundResult {
            round: 1,
            text: "Hypothesis A".into(),
            sbe_score: 0.8,
            purity: 0.1, // low purity
            fidelity: 0.5,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.0),
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // Round 2
        sieve.record_round(RoundResult {
            round: 2,
            text: "Hypothesis B".into(),
            sbe_score: 0.8,
            purity: 0.1, // low purity
            fidelity: 0.5,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.8), // large diff -> oscillation 1
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        assert!(
            !sieve.must_terminate(),
            "Should not terminate yet (only 1 flip)"
        );

        // Round 3
        sieve.record_round(RoundResult {
            round: 3,
            text: "Hypothesis A again".into(),
            sbe_score: 0.8,
            purity: 0.1,
            fidelity: 0.5,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.1), // diff from 0.8 is 0.7 -> oscillation 2
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // 3 sterile rounds with low purity would DEFINITELY terminate normally.
        // But we have 2 swap flips.
        assert!(
            !sieve.must_terminate(),
            "Phase oscillation should bypass sterility kill_count"
        );
    }

    // ---------------------------------------------------------------
    // Audit Hardening Layer Tests (2026-02-20)
    // ---------------------------------------------------------------

    #[test]
    fn test_invariant_violation_terminates() {
        use crate::omega_engine::omega_engine_physics::{
            ConservationCheck, InvariantPreservationConstraint,
        };

        let mut constraint = InvariantPreservationConstraint::unchecked();
        constraint.hermiticity = ConservationCheck::Violated("H ≠ H†".into());

        let mut sieve =
            EpistemicSieve::new(&PhysicsDomain::Unknown).with_invariant_constraint(constraint);

        // Even with a productive first round, invariant violation terminates.
        sieve.record_round(round(1, 0.9, 3, vec!["test"], None));

        assert!(sieve.must_terminate(), "Invariant violation must terminate");

        match sieve.verdict() {
            EpistemicVerdict::Falsified {
                reason,
                known_dead_ends,
                ..
            } => {
                assert!(reason.contains("Invariant Violation"), "Reason: {}", reason);
                assert!(!known_dead_ends.is_empty());
            }
            other => panic!(
                "Expected Falsified from invariant violation, got {:?}",
                other
            ),
        }
    }

    #[test]
    fn test_assumed_invariant_demotes_confidence() {
        use crate::omega_engine::omega_engine_physics::{
            ConservationCheck, InvariantPreservationConstraint,
        };

        let mut constraint = InvariantPreservationConstraint::unchecked();
        constraint.hermiticity = ConservationCheck::Analytical("Proven".into());
        constraint.unitarity = ConservationCheck::Assumed; // Assumed, not proven

        let mut sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics)
            .with_invariant_constraint(constraint);

        sieve.record_round(RoundResult {
            round: 1,
            text: "Good functor output via Compress".into(),
            sbe_score: 0.95,
            purity: 0.99,
            fidelity: 0.95,
            new_invariant_structures: 3,
            resources_burned: 0,
            testable_proposals: vec!["t1".into(), "t2".into(), "t3".into()],
            alerts: vec![],
            edit_distance_from_previous: None,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        match sieve.verdict() {
            EpistemicVerdict::Constructed { confidence, .. } => {
                // Should be Conditional, not High, because unitarity is assumed.
                assert!(
                    matches!(confidence, EpistemicConfidence::Conditional(_)),
                    "Assumed invariant should demote to Conditional, got {:?}",
                    confidence
                );
            }
            other => panic!("Expected Constructed, got {:?}", other),
        }
    }

    #[test]
    fn test_all_proven_invariants_allow_high_confidence() {
        use crate::omega_engine::omega_engine_physics::{
            ConservationCheck, InvariantPreservationConstraint,
        };

        let constraint = InvariantPreservationConstraint {
            hermiticity: ConservationCheck::Analytical("H = H†".into()),
            unitarity: ConservationCheck::Analytical("U†U = I".into()),
            fermi_anticommutation: ConservationCheck::Numerical {
                epsilon: 1e-10,
                test_size: 100,
            },
            conservation_law: ConservationCheck::Analytical("N conserved".into()),
            domain_constraints: vec![],
        };

        let mut sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics)
            .with_invariant_constraint(constraint);

        sieve.record_round(RoundResult {
            round: 1,
            text: "Excellent functor output via Compress".into(),
            sbe_score: 0.95,
            purity: 0.99,
            fidelity: 0.95,
            new_invariant_structures: 3,
            resources_burned: 0,
            testable_proposals: vec!["t1".into(), "t2".into(), "t3".into()],
            alerts: vec![],
            edit_distance_from_previous: None,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        match sieve.verdict() {
            EpistemicVerdict::Constructed { confidence, .. } => {
                assert_eq!(
                    confidence,
                    EpistemicConfidence::High,
                    "All proven invariants should allow High confidence"
                );
            }
            other => panic!("Expected Constructed, got {:?}", other),
        }
    }

    #[test]
    fn test_decoherence_detector_purity_jump() {
        let detector = DecoherenceDetector::default();

        let prev = RoundResult {
            round: 1,
            text: "Round 1".into(),
            sbe_score: 0.5,
            purity: 0.3,
            fidelity: 0.5,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: None,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        };

        let curr = RoundResult {
            round: 2,
            text: "Round 2".into(),
            sbe_score: 0.5,
            purity: 0.9, // Jump of 0.6 — exceeds threshold 0.3
            fidelity: 0.9,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.3),
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        };

        // Without evidence: should fire
        let alert = detector.check(&prev, &curr, false, 2);
        assert!(
            alert.is_some(),
            "Purity jump without evidence should fire alert"
        );
        assert_eq!(
            alert.as_ref().unwrap().alert_type,
            DecoherenceAlertType::PurityJump
        );

        // With evidence: should NOT fire
        let alert2 = detector.check(&prev, &curr, true, 2);
        assert!(
            alert2.is_none(),
            "Purity jump WITH evidence should not fire"
        );
    }

    #[test]
    fn test_decoherence_detector_wired_into_sieve() {
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);

        // Round 1: low purity
        sieve.record_round(RoundResult {
            round: 1,
            text: "Round 1".into(),
            sbe_score: 0.5,
            purity: 0.2,
            fidelity: 0.3,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: None,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // Round 2: purity jumps to 0.9 without evidence
        sieve.record_round(RoundResult {
            round: 2,
            text: "Round 2".into(),
            sbe_score: 0.5,
            purity: 0.9,
            fidelity: 0.9,
            new_invariant_structures: 0, // No new evidence
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.3),
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        assert!(
            !sieve.decoherence_alerts.is_empty(),
            "Decoherence alert should have been recorded"
        );
        assert_eq!(
            sieve.decoherence_alerts[0].alert_type,
            DecoherenceAlertType::PurityJump
        );
    }

    #[test]
    fn test_hypothesis_coherence_check() {
        let detector = DecoherenceDetector::default();

        // Coherence drops from 0.8 to 0.3 without evidence = alert
        let alert = detector.check_hypothesis_coherence(0.8, 0.3, false, 3);
        assert!(
            alert.is_some(),
            "Coherence drop without evidence should fire"
        );
        assert_eq!(
            alert.as_ref().unwrap().alert_type,
            DecoherenceAlertType::HypothesisCollapse
        );

        // Same drop WITH evidence = no alert
        let alert2 = detector.check_hypothesis_coherence(0.8, 0.3, true, 3);
        assert!(
            alert2.is_none(),
            "Coherence drop WITH evidence should not fire"
        );
    }

    #[test]
    fn test_phase_context_incomplete() {
        use crate::omega_engine::omega_engine_physics::{
            CouplingRegime, LatticeSizeRegime, NodalStructure, PhaseContext,
        };

        let ctx = PhaseContext::unspecified();
        assert!(
            ctx.is_incomplete(),
            "Fully unspecified context is incomplete"
        );

        let ctx2 = PhaseContext {
            coupling_regime: CouplingRegime::Strong,
            lattice_size_regime: LatticeSizeRegime::Large,
            hamiltonian_family: "Hubbard".into(),
            nodal_assumptions: NodalStructure::FixedNode,
            valid_phase_description: Some("Mott insulator".into()),
            falsifiability_floor: Some(16),
        };
        assert!(
            !ctx2.is_incomplete(),
            "Fully specified context is not incomplete"
        );
    }

    #[test]
    fn test_phase_context_demotes_confidence() {
        use crate::omega_engine::omega_engine_physics::PhaseContext;

        let mut sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics)
            .with_phase_context(PhaseContext::unspecified());

        sieve.record_round(RoundResult {
            round: 1,
            text: "Good functor output via Compress".into(),
            sbe_score: 0.95,
            purity: 0.99,
            fidelity: 0.95,
            new_invariant_structures: 3,
            resources_burned: 0,
            testable_proposals: vec!["t1".into(), "t2".into(), "t3".into()],
            alerts: vec![],
            edit_distance_from_previous: None,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        match sieve.verdict() {
            EpistemicVerdict::Constructed { confidence, .. } => {
                assert!(
                    matches!(confidence, EpistemicConfidence::Conditional(_)),
                    "Incomplete phase context should demote to Conditional, got {:?}",
                    confidence
                );
            }
            other => panic!("Expected Constructed, got {:?}", other),
        }
    }

    #[test]
    fn test_novelty_anchor_complete_vs_incomplete() {
        use crate::omega_engine::omega_engine_physics::BaselineNoveltyAnchor;

        let complete = BaselineNoveltyAnchor {
            baseline_method: "AFQMC".into(),
            baseline_capability: "Polynomial-time for positive-definite H".into(),
            claimed_addition: "Extension to frustrated lattices via contour deformation".into(),
            is_falsifiable: true,
            literature_anchor: Some("arXiv:2301.12345".into()),
            baseline_year: Some(2023),
        };
        assert!(complete.is_complete());

        let incomplete = BaselineNoveltyAnchor {
            baseline_method: "".into(),
            baseline_capability: "".into(),
            claimed_addition: "Something new".into(),
            is_falsifiable: false,
            literature_anchor: None,
            baseline_year: None,
        };
        assert!(!incomplete.is_complete());
    }

    #[test]
    fn test_anti_morphism_synthesis_new_traps() {
        use crate::omega_engine::omega_engine_trace::{AntiMorphismConstraint, TrapSignature};

        // Test QuantumInterferenceErased
        let sig = TrapSignature {
            dominant_trap: TrapDetector::QuantumInterferenceErased,
            frequency: 0.9,
            average_round_of_failure: 2.0,
            lineage_span: 3,
            cost_burden: 1.5,
            detector_profile: vec![TrapDetector::QuantumInterferenceErased],
            evidence_samples: vec!["Sign treated as noise".into()],
        };
        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert!(anti
            .mandatory_outputs
            .contains(&"QuantumInterferencePreservation".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"SignCoherenceProof".into()));

        // Test PrematureCognitiveDecoherence
        let sig2 = TrapSignature {
            dominant_trap: TrapDetector::PrematureCognitiveDecoherence,
            frequency: 0.7,
            average_round_of_failure: 3.0,
            lineage_span: 2,
            cost_burden: 1.0,
            detector_profile: vec![TrapDetector::PrematureCognitiveDecoherence],
            evidence_samples: vec!["Collapsed without evidence".into()],
        };
        let anti2 = AntiMorphismConstraint::synthesize(&sig2);
        assert!(anti2
            .mandatory_outputs
            .contains(&"HypothesisSuperpositionMaintained".into()));
        assert!(anti2
            .additional_detectors
            .contains(&TrapDetector::PrematureHypothesisCollapse));
    }

    #[test]
    fn test_hypothesis_superposition_coherence() {
        use crate::omega_engine::omega_engine_trace::{Hypothesis, HypothesisSuperposition};

        let mut sup = HypothesisSuperposition::new(vec![
            Hypothesis {
                id: "h1".into(),
                claim: "FSP is NP-hard".into(),
                confidence: 0.5,
                evidence_for: vec!["Known reductions".into()],
                evidence_against: vec![],
                trace: None,
            },
            Hypothesis {
                id: "h2".into(),
                claim: "FSP admits quasi-poly approx".into(),
                confidence: 0.5,
                evidence_for: vec![],
                evidence_against: vec![],
                trace: None,
            },
        ]);

        assert!(
            (sup.coherence - 1.0).abs() < 1e-10,
            "Equal-weight hypotheses should have coherence 1.0"
        );

        // Collapse one
        sup.hypotheses[0].confidence = 0.9;
        sup.hypotheses[1].confidence = 0.1;
        sup.recompute_coherence();
        assert!(
            sup.coherence < 0.8,
            "Unequal weights should reduce coherence, got {}",
            sup.coherence
        );
    }

    // ---------------------------------------------------------------
    // Oscillation Survival Tests (FSP Round 001 - P3)
    // ---------------------------------------------------------------
    // These tests verify that sign-oscillating morphisms survive the sieve
    // instead of being killed by the 3-strike rule.

    #[test]
    fn test_sign_oscillating_morphism_survives_sieve() {
        // Create a sieve with multiple "sterile" rounds that oscillate
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics);

        // Round 1: sterile, but will start oscillation pattern
        sieve.record_round(RoundResult {
            round: 1,
            text: "Hypothesis A: Sign is +1".into(),
            sbe_score: 0.6,
            purity: 0.2, // Low purity would normally trigger kill
            fidelity: 0.5,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.0),
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // Round 2: oscillate back (big edit distance jump)
        sieve.record_round(RoundResult {
            round: 2,
            text: "Hypothesis B: Sign is -1".into(),
            sbe_score: 0.6,
            purity: 0.2,
            fidelity: 0.5,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.7), // Big change -> flip
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // Round 3: oscillate again
        sieve.record_round(RoundResult {
            round: 3,
            text: "Hypothesis A: Sign is +1 again".into(),
            sbe_score: 0.6,
            purity: 0.2,
            fidelity: 0.5,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.1), // Change from 0.7 is big
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // Verify: 3 sterile rounds with low purity would normally terminate
        // BUT the oscillation (swap_flips >= 2) should bypass termination
        assert!(
            sieve.sign_tracker.swap_flips() >= 2,
            "Should have detected at least 2 sign oscillations, got {}",
            sieve.sign_tracker.swap_flips()
        );
        assert!(
            !sieve.must_terminate(),
            "Sign-oscillating morphism should NOT be killed - this is FSP manifesting"
        );
    }

    #[test]
    fn test_sign_cancellation_routes_to_lefschetz_not_kill() {
        use crate::ascent::lambdas::l097::linear::Parity;
        use crate::ascent::lambdas::l097::linear::{SignAccumulator, SignSnapshot, SignTraceData};

        // Create SignTraceData with high cancellation pattern
        // This simulates the FSP: signs alternating rapidly
        let mut acc = SignAccumulator::new();
        let mut snapshots = vec![];

        // Create alternating pattern: Even -> Odd -> Even -> Odd -> Even
        snapshots.push(SignSnapshot {
            step: 0,
            sign: Parity::Even,
            parity: Parity::Even,
            cause: "init".into(),
        });

        acc.record_swap(Parity::Odd, Parity::Odd); // flip
        snapshots.push(SignSnapshot {
            step: 1,
            sign: acc.current_sign(),
            parity: Parity::Odd,
            cause: "swap".into(),
        });

        acc.record_swap(Parity::Odd, Parity::Odd); // flip back
        snapshots.push(SignSnapshot {
            step: 2,
            sign: acc.current_sign(),
            parity: Parity::Even,
            cause: "swap".into(),
        });

        acc.record_swap(Parity::Odd, Parity::Odd); // flip
        snapshots.push(SignSnapshot {
            step: 3,
            sign: acc.current_sign(),
            parity: Parity::Odd,
            cause: "swap".into(),
        });

        acc.record_swap(Parity::Odd, Parity::Odd); // flip back
        snapshots.push(SignSnapshot {
            step: 4,
            sign: acc.current_sign(),
            parity: Parity::Even,
            cause: "swap".into(),
        });

        let trace_data = SignTraceData::from_accumulator(&acc, snapshots);

        // Verify cancellation pattern is detected
        assert!(
            trace_data.has_cancellation_pattern(),
            "Should detect high-frequency sign cancellation pattern (severity: {})",
            trace_data.cancellation_severity()
        );
        assert!(
            trace_data.cancellation_severity() > 0.6,
            "Cancellation severity should be > 0.6, got {}",
            trace_data.cancellation_severity()
        );

        // Now verify that detect_conceptual_loop returns FALSE for this pattern
        // (meaning: do NOT kill, route to Lefschetz instead)
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics);

        // Inject the accumulator state into the sieve
        sieve.sign_tracker = acc;
        sieve.sign_snapshots = trace_data.round_signs.clone();

        // Add 3 sterile rounds (would normally trigger loop detection)
        sieve.record_round(round(1, 0.5, 0, vec![], None));
        sieve.record_round(round(2, 0.5, 0, vec![], Some(0.15)));
        sieve.record_round(round(3, 0.5, 0, vec![], Some(0.08))); // converging

        // The conceptual loop detector should return FALSE
        // because has_cancellation_pattern() is true
        assert!(
            !sieve.detect_conceptual_loop(),
            "Sign cancellation pattern should exempt from conceptual loop detection"
        );
    }

    #[test]
    fn test_verdict_not_falsified_when_oscillating() {
        // Verify the full verdict pipeline respects oscillation bypass
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics);

        // Create a scenario that would normally falsify:
        // - Low purity
        // - No invariants
        // - No tests
        // BUT with oscillation pattern

        // Round 1
        sieve.record_round(RoundResult {
            round: 1,
            text: "Attempt A".into(),
            sbe_score: 0.5,
            purity: 0.15, // Very low
            fidelity: 0.3,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.0),
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // Round 2: oscillate
        sieve.record_round(RoundResult {
            round: 2,
            text: "Attempt B (different direction)".into(),
            sbe_score: 0.5,
            purity: 0.15,
            fidelity: 0.3,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.9), // Big jump -> oscillation 1
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // Round 3: oscillate back
        sieve.record_round(RoundResult {
            round: 3,
            text: "Attempt A again".into(),
            sbe_score: 0.5,
            purity: 0.15,
            fidelity: 0.3,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.1), // Drop from 0.9 -> oscillation 2
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // Check: must_terminate should be false due to oscillation bypass
        assert!(
            !sieve.must_terminate(),
            "Oscillating morphism should not terminate (swap_flips: {})",
            sieve.sign_tracker.swap_flips()
        );

        // The verdict should be Plausible, not Falsified
        match sieve.verdict() {
            EpistemicVerdict::Plausible {
                reason,
                remaining_budget,
                ..
            } => {
                assert!(
                    remaining_budget > 0,
                    "Should have remaining budget: reason = {}",
                    reason
                );
            }
            EpistemicVerdict::Falsified { reason, .. } => {
                panic!(
                    "Should NOT be Falsified due to oscillation bypass: {}",
                    reason
                );
            }
            EpistemicVerdict::Constructed { .. } => {
                panic!("Should not be Constructed (no invariants)");
            }
            EpistemicVerdict::SignObstruction { .. } => {
                // SignObstruction is also acceptable
            }
            _ => panic!("Expected Plausible or SignObstruction"),
        }
    }

    #[test]
    fn test_sign_tracker_wired_to_sieve_record_round() {
        // Verify that sieve.record_round properly updates sign_tracker
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);

        assert_eq!(
            sieve.sign_tracker.swap_flips(),
            0,
            "Initial swap_flips should be 0"
        );
        assert!(
            sieve.sign_snapshots.is_empty(),
            "Initial snapshots should be empty"
        );

        // First round: establishes baseline
        sieve.record_round(round(1, 0.5, 0, vec![], Some(0.5)));

        assert_eq!(
            sieve.sign_snapshots.len(),
            1,
            "Should have 1 snapshot after round 1"
        );

        // Second round: same edit distance (no oscillation)
        sieve.record_round(round(2, 0.5, 0, vec![], Some(0.5)));

        assert_eq!(
            sieve.sign_snapshots.len(),
            2,
            "Should have 2 snapshots after round 2"
        );
        // No oscillation because edit distances are the same
        assert_eq!(sieve.sign_tracker.swap_flips(), 0, "No oscillation yet");

        // Third round: different edit distance (oscillation!)
        sieve.record_round(round(3, 0.5, 0, vec![], Some(0.1)));

        assert_eq!(
            sieve.sign_snapshots.len(),
            3,
            "Should have 3 snapshots after round 3"
        );
        // The difference |0.1 - 0.5| = 0.4 > 0.05 threshold -> oscillation detected
        assert!(
            sieve.sign_tracker.swap_flips() >= 1,
            "Should detect oscillation from edit distance change"
        );
    }

    #[test]
    fn test_cancellation_severity_gradient() {
        use crate::ascent::lambdas::l097::linear::Parity;
        use crate::ascent::lambdas::l097::linear::{SignSnapshot, SignTraceData};

        // Test: 0% alternation (all same sign)
        let stable_snapshots = vec![
            SignSnapshot {
                step: 0,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "init".into(),
            },
            SignSnapshot {
                step: 1,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "stable".into(),
            },
            SignSnapshot {
                step: 2,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "stable".into(),
            },
            SignSnapshot {
                step: 3,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "stable".into(),
            },
        ];
        let stable_trace = SignTraceData {
            accumulated_sign: Parity::Even,
            odd_morphism_count: 0,
            koszul_flips: 0,
            round_signs: stable_snapshots,
        };
        assert!(
            stable_trace.cancellation_severity() < 0.01,
            "Stable signs should have near-zero cancellation"
        );
        assert!(
            !stable_trace.has_cancellation_pattern(),
            "Stable signs should NOT have cancellation pattern"
        );

        // Test: 50% alternation
        let half_snapshots = vec![
            SignSnapshot {
                step: 0,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "init".into(),
            },
            SignSnapshot {
                step: 1,
                sign: Parity::Odd,
                parity: Parity::Odd,
                cause: "flip".into(),
            },
            SignSnapshot {
                step: 2,
                sign: Parity::Odd,
                parity: Parity::Odd,
                cause: "stable".into(),
            },
            SignSnapshot {
                step: 3,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "flip".into(),
            },
        ];
        let half_trace = SignTraceData {
            accumulated_sign: Parity::Even,
            odd_morphism_count: 2,
            koszul_flips: 2,
            round_signs: half_snapshots,
        };
        let severity_50 = half_trace.cancellation_severity();
        assert!(
            (severity_50 - 0.666).abs() < 0.1,
            "50% alternation should have severity ~0.67, got {}",
            severity_50
        );

        // Test: 100% alternation (worst case FSP)
        let full_snapshots = vec![
            SignSnapshot {
                step: 0,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "init".into(),
            },
            SignSnapshot {
                step: 1,
                sign: Parity::Odd,
                parity: Parity::Odd,
                cause: "flip".into(),
            },
            SignSnapshot {
                step: 2,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "flip".into(),
            },
            SignSnapshot {
                step: 3,
                sign: Parity::Odd,
                parity: Parity::Odd,
                cause: "flip".into(),
            },
        ];
        let full_trace = SignTraceData {
            accumulated_sign: Parity::Odd,
            odd_morphism_count: 3,
            koszul_flips: 3,
            round_signs: full_snapshots,
        };
        assert!(
            full_trace.cancellation_severity() > 0.99,
            "100% alternation should have severity 1.0, got {}",
            full_trace.cancellation_severity()
        );
        assert!(
            full_trace.has_cancellation_pattern(),
            "Full alternation should trigger cancellation pattern"
        );
    }

    // ---------------------------------------------------------------
    // FSP Round 001 Branch 4 — Integration Tests
    // ---------------------------------------------------------------

    #[test]
    fn test_fsp_trap_routing_to_sign_obstruction() {
        use crate::ascent::lambdas::l097::linear::Parity;
        use crate::ascent::lambdas::l097::linear::{SignAccumulator, SignSnapshot};

        let mut sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics);

        // Inject sign cancellation: alternating Even/Odd pattern
        let mut acc = SignAccumulator::new();
        let mut snapshots = vec![SignSnapshot {
            step: 0,
            sign: Parity::Even,
            parity: Parity::Even,
            cause: "init".into(),
        }];
        for i in 1..=4 {
            acc.record_swap(Parity::Odd, Parity::Odd);
            snapshots.push(SignSnapshot {
                step: i,
                sign: acc.current_sign(),
                parity: if i % 2 == 1 {
                    Parity::Odd
                } else {
                    Parity::Even
                },
                cause: "swap".into(),
            });
        }
        sieve.sign_tracker = acc;
        sieve.sign_snapshots = snapshots;

        // Record a round with ClassicalSignAnsatz trap (severity 0.95 triggers termination
        // AND is in the oscillation-trap list, routing to SignObstruction).
        sieve.record_round(RoundResult {
            round: 1,
            text: "Sign treated classically — FSP trap".into(),
            sbe_score: 0.7,
            purity: 0.5,
            fidelity: 0.5,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![TrapAlert {
                detector: TrapDetector::ClassicalSignAnsatz,
                severity: 0.95,
                evidence: "FixedNodeApproximation regression".into(),
                historical_context: "FSP dead-end pattern".into(),
                round: 1,
                lambda_subgraph: None,
            }],
            edit_distance_from_previous: None,
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        assert!(
            sieve.must_terminate(),
            "Severe trap (0.95) must trigger termination"
        );

        match sieve.verdict() {
            EpistemicVerdict::SignObstruction { severity, .. } => {
                assert!(
                    severity > 0.0,
                    "SignObstruction should carry non-zero severity"
                );
            }
            other => panic!(
                "Expected SignObstruction (FSP trap with sign cancellation), got {:?}",
                other
            ),
        }
    }

    #[test]
    fn test_oscillation_bypass_sterility() {
        let mut sieve = EpistemicSieve::new(&PhysicsDomain::StatisticalMechanics);

        // Round 1: sterile, baseline edit distance
        sieve.record_round(RoundResult {
            round: 1,
            text: "Sterile round A".into(),
            sbe_score: 0.5,
            purity: 0.2,
            fidelity: 0.3,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.0),
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // Round 2: edit distance jump (0.0 -> 0.8, diff=0.8 > 0.05 -> swap flip 1)
        sieve.record_round(RoundResult {
            round: 2,
            text: "Sterile round B (oscillation)".into(),
            sbe_score: 0.5,
            purity: 0.2,
            fidelity: 0.3,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.8),
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        // Round 3: edit distance drop (0.8 -> 0.1, diff=0.7 > 0.05 -> swap flip 2)
        sieve.record_round(RoundResult {
            round: 3,
            text: "Sterile round A again (oscillation)".into(),
            sbe_score: 0.5,
            purity: 0.2,
            fidelity: 0.3,
            new_invariant_structures: 0,
            resources_burned: 0,
            testable_proposals: vec![],
            alerts: vec![],
            edit_distance_from_previous: Some(0.1),
            manifold_assessment: None,
            hilbert_bridge: None,
            sign_resolution: None,
        });

        assert!(
            sieve.sign_tracker.swap_flips() >= 2,
            "Should have >= 2 swap flips from edit distance oscillation, got {}",
            sieve.sign_tracker.swap_flips()
        );
        assert!(
            !sieve.must_terminate(),
            "Oscillation (swap_flips >= 2) must bypass sterility kill \
             even with 3 sterile rounds and low purity"
        );
    }

    #[test]
    fn test_t_duality_equivalence() {
        let sieve = EpistemicSieve::new(&PhysicsDomain::Unknown);

        // Begemot: maximum expansion (R -> inf)
        let monkey_output = "We analyze the manifold and find euler=2 and betti=0. The winding modes are high, momentum is low.";
        // Woland: maximum compression (R -> 0)
        let sentinel_output =
            "The contracted space yields euler=2 and betti=0. Winding and momentum swap.";

        let verdict = sieve.check_t_duality_equivalence(monkey_output, sentinel_output);
        assert!(
            verdict.is_some(),
            "T-dual outputs should yield SovereignMirror"
        );

        if let Some(EpistemicVerdict::SovereignMirror { invariant_match }) = verdict {
            assert!(invariant_match.contains("Euler: 2"));
            assert!(invariant_match.contains("Betti1: 0"));
        } else {
            panic!("Expected SovereignMirror verdict");
        }

        // Falsification case: differing betti number
        let false_sentinel = "The contracted space yields euler=2 and betti=1.";
        let false_verdict = sieve.check_t_duality_equivalence(monkey_output, false_sentinel);
        assert!(
            false_verdict.is_none(),
            "Different betti numbers should not yield SovereignMirror"
        );
    }

    // ---------------------------------------------------------------
    // Severity weight property tests
    // ---------------------------------------------------------------

    #[test]
    fn test_all_severity_weights_bounded() {
        for detector in TrapDetector::all() {
            let weight = detector.severity_weight();
            assert!(
                (0.0..=1.0).contains(&weight),
                "{:?} has out-of-range severity weight: {}",
                detector,
                weight
            );
        }
    }

    #[test]
    fn test_fatal_traps_have_maximum_severity() {
        // These should be severity 1.0 (FATAL)
        assert_eq!(TrapDetector::ConceptualAttractorLoop.severity_weight(), 1.0);
        assert_eq!(
            TrapDetector::ConstructorCounterfactualViolation.severity_weight(),
            1.0
        );
        assert_eq!(
            TrapDetector::NPHardnessBarrierViolation.severity_weight(),
            1.0
        );
        assert_eq!(TrapDetector::GodelianExploitDetector.severity_weight(), 1.0);
        assert_eq!(TrapDetector::PrematureSheafification.severity_weight(), 1.0);
    }

    #[test]
    fn test_trap_detector_all_has_correct_count() {
        let all = TrapDetector::all();
        // Count should match the number of enum variants (currently 33)
        assert_eq!(all.len(), 37);
    }

    // ---------------------------------------------------------------
    // EpistemicConfidence tests
    // ---------------------------------------------------------------

    #[test]
    fn test_epistemic_confidence_serialization_roundtrip() {
        let confidences = vec![
            EpistemicConfidence::High,
            EpistemicConfidence::Medium,
            EpistemicConfidence::Low,
        ];
        for c in confidences {
            let json = serde_json::to_string(&c).unwrap();
            let restored: EpistemicConfidence = serde_json::from_str(&json).unwrap();
            assert_eq!(c, restored);
        }
    }

    // ---------------------------------------------------------------
    // TrapAlert construction and serialization
    // ---------------------------------------------------------------

    #[test]
    fn test_trap_alert_serialization_roundtrip() {
        let alert = TrapAlert {
            detector: TrapDetector::ConceptualAttractorLoop,
            severity: 0.95,
            evidence: "Orbiting detected".into(),
            historical_context: "Known dead-end".into(),
            round: 3,
            lambda_subgraph: None,
        };

        let json = serde_json::to_string(&alert).unwrap();
        let restored: TrapAlert = serde_json::from_str(&json).unwrap();
        assert_eq!(restored.detector, TrapDetector::ConceptualAttractorLoop);
        assert!((restored.severity - 0.95).abs() < 1e-10);
        assert_eq!(restored.round, 3);
    }

    // ---------------------------------------------------------------
    // Gravitational anomaly detection
    // ---------------------------------------------------------------

    #[test]
    fn test_detect_gravitational_anomaly_none_when_matched() {
        let problem = ProblemVector { constraints: 3 };
        let generated = GeneratedCode { variables: 3 };

        let result = detect_gravitational_anomaly(&problem, &generated);
        assert!(result.is_none(), "No anomaly when dimensions match");
    }

    #[test]
    fn test_detect_gravitational_anomaly_detected() {
        let problem = ProblemVector { constraints: 2 };
        let generated = GeneratedCode { variables: 5 };

        let result = detect_gravitational_anomaly(&problem, &generated);
        assert!(result.is_some());
        let anomaly = result.unwrap();
        assert_eq!(anomaly.problem_dim, 2);
        assert_eq!(anomaly.code_dim, 5);
        assert_eq!(anomaly.excess_dimensions, 3);
    }

    #[test]
    fn test_problem_vector_constraint_rank() {
        let empty = ProblemVector { constraints: 0 };
        assert_eq!(empty.constraint_rank(), 0);

        let three = ProblemVector { constraints: 3 };
        assert_eq!(three.constraint_rank(), 3);
    }

    #[test]
    fn test_generated_code_variable_count() {
        let code = GeneratedCode { variables: 7 };
        assert_eq!(code.variable_count(), 7);
    }

    #[test]
    fn test_generated_code_apply_constraint_reduces_variables() {
        use crate::omega_engine::omega_engine_trace::{
            AntiMorphismConstraint, ConstraintType, TrapSignature,
        };

        let mut code = GeneratedCode { variables: 5 };

        let constraint = AntiMorphismConstraint {
            target_signature: TrapSignature {
                dominant_trap: TrapDetector::GravitationalAnomaly,
                frequency: 0.5,
                average_round_of_failure: 2.0,
                lineage_span: 1,
                cost_burden: 1.0,
                detector_profile: vec![],
                evidence_samples: vec![],
            },
            forbidden_topology: vec![],
            enforced_invariants: vec![],
            round_protocol_override: None,
            additional_detectors: vec![],
            mandatory_outputs: vec![],
            minimum_resource_burn: None,
            solution_shape_override: None,
            intent_override: None,
            target_dimension: None,
            constraint_type: Some(ConstraintType::ProjectOut),
            strength: None,
        };

        let result = code.apply_constraint(constraint);
        assert!(result.is_ok());
        assert_eq!(
            code.variable_count(),
            4,
            "ProjectOut should reduce variables by 1"
        );
    }

    // ---------------------------------------------------------------
    // EpistemicVerdict serialization
    // ---------------------------------------------------------------

    #[test]
    fn test_epistemic_verdict_constructed_serialization() {
        let verdict = EpistemicVerdict::Constructed {
            confidence: EpistemicConfidence::High,
            invariant_summary: "Energy conservation verified".into(),
            tests: vec!["T->0 limit".into(), "Unitarity check".into()],
        };

        let json = serde_json::to_string(&verdict).unwrap();
        let restored: EpistemicVerdict = serde_json::from_str(&json).unwrap();
        match restored {
            EpistemicVerdict::Constructed {
                confidence, tests, ..
            } => {
                assert_eq!(confidence, EpistemicConfidence::High);
                assert_eq!(tests.len(), 2);
            }
            other => panic!("Expected Constructed, got {:?}", other),
        }
    }

    #[test]
    fn test_epistemic_verdict_falsified_serialization() {
        let verdict = EpistemicVerdict::Falsified {
            reason: "Violated causality".into(),
            primary_trap: Some(TrapDetector::CircularFormalism),
            known_dead_ends: vec!["circular argument".into()],
            uncertainty_statement: "Cannot proceed".into(),
        };

        let json = serde_json::to_string(&verdict).unwrap();
        let restored: EpistemicVerdict = serde_json::from_str(&json).unwrap();
        match restored {
            EpistemicVerdict::Falsified {
                primary_trap,
                known_dead_ends,
                ..
            } => {
                assert_eq!(primary_trap, Some(TrapDetector::CircularFormalism));
                assert_eq!(known_dead_ends.len(), 1);
            }
            other => panic!("Expected Falsified, got {:?}", other),
        }
    }

    // ---------------------------------------------------------------
    // Sieve: manifold confidence initialization
    // ---------------------------------------------------------------

    #[test]
    fn test_sieve_manifold_confidence_by_domain() {
        let qft = EpistemicSieve::new(&PhysicsDomain::QuantumFieldTheory {
            subfield: crate::omega_engine::omega_engine_physics::QFTSubfield::Perturbative,
        });
        assert!(
            qft.manifold_confidence > 0.5,
            "QFT (known domain) should start with high confidence"
        );

        let unknown = EpistemicSieve::new(&PhysicsDomain::Unknown);
        assert!(
            unknown.manifold_confidence < 0.5,
            "Unknown domain should start with low confidence"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__pipeline__epistemic_sieve.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__epistemic_sieve.rs bytes=5088 sha256=3b64de9b5a3015779f1d440b6eb28b4399c5826d190e1fc3e7b649fbb77efbb4
use serde::{Deserialize, Serialize};
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum TrapDetector {
    HiddenBoundaryCondition,
    ImperativeCodeFallback,
    CategoryTheoryLexiconViolation,
    UrosMappingViolation,
    DomainSpecificFileHallucination,
    MisappliedSymmetry,
    RenormalizedRestatement,
    TextbookRegression,
    DimensionalAbstractionDrift,
    ConceptualAttractorLoop,
    ElegantNonsense,
    CircularFormalism,
    FixedNodeApproximation,
    ConstrainedPathMonteCarlo,
    ClassicalSignAnsatz,
    SignSmoothingRegression,
    CanonicalMCRegression,
    ExactDiagSaturationRegression,
    TopologicalBerryPhaseOmission,
    QuantumInterferenceErased,
    ThermodynamicLimitAvoidance,
    NodalAnsatzValidationMissing,
    ImplicitSymmetryAssumption,
    ComputationalAdvantageUnquantified,
    PrematureCognitiveDecoherence,
    PrematureHypothesisCollapse,
    ConstructorCounterfactualViolation,
    StatisticalThermodynamicApproximation,
    InfiniteTimeAveragingViolation,
    IntuitionisticLogicViolation,
    FloerWallCrossingViolation,
    MarkovBlanketViolation,
    NonZWTransformProposed,
    NPHardnessBarrierViolation,
    GodelianExploitDetector,
    GravitationalAnomaly,
    PrematureSheafification,
    ThermodynamicIrreversibility,
    SwamplandPathology,
    ConformalAnomalyBRST,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TrapAlert {
    pub detector: TrapDetector,
    pub severity: f64,
    pub evidence: String,
    pub historical_context: String,
    pub round: u8,
    pub lambda_subgraph: Option<String>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EpistemicVerdict {
    Constructed {
        confidence: EpistemicConfidence,
        invariant_summary: String,
        tests: Vec<String>,
    },
    Plausible {
        reason: String,
        suggested_reframe: Option<String>,
        remaining_budget: u8,
    },
    Falsified {
        reason: String,
        primary_trap: Option<TrapDetector>,
        known_dead_ends: Vec<String>,
        uncertainty_statement: String,
    },
    SignObstruction {
        pattern: crate::obstruction_engine::types::sign_cancellation::SignCancellationPattern,
        severity: f64,
        mitigation: String,
        trace_data: crate::obstruction_engine::observables::sign_trace::SignTraceData,
    },
    SovereignMirror {
        invariant_match: String,
    },
    // GreenSchwarzCancellation {
    //     b_field_constraint: crate::obstruction_engine::types::forge_types::AntiMorphismConstraint,
    // },
    TopologicallyIrreducible {
        reason: String,
        stable_norm: f64,
    },
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum EpistemicConfidence {
    High,
    Medium,
    Low,
    Conditional(String),
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum CognitiveMeasurement {
    SBEValidation,
    CuratorVerdict,
    CanonicalCrystallization,
    FitnessUpdate,
    BridgeExport,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MeasurementEvent {
    pub operator: CognitiveMeasurement,
    pub pre_entropy: f64,
    pub post_entropy: f64,
    pub round: u8,
    pub purity_at_measurement: f64,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HilbertBridge {
    pub projected_purity: f64,
    pub projected_fidelity: f64,
    pub projected_entropy: f64,
    pub decoherence_cause: Option<TrapDetector>,
    pub measurement_history: Vec<MeasurementEvent>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DecoherenceAlert {
    pub alert_type: DecoherenceAlertType,
    pub severity: f64,
    pub message: String,
    pub round: u8,
    pub lambda_subgraph: Option<String>,
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum DecoherenceAlertType {
    EntropyCollapse,
    PurityJump,
    HypothesisCollapse,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RoundResult {
    pub round: u8,
    pub text: String,
    pub sbe_score: f64,
    #[serde(default)]
    pub purity: f64,
    #[serde(default)]
    pub fidelity: f64,
    pub new_invariant_structures: u32,
    pub testable_proposals: Vec<String>,
    pub alerts: Vec<TrapAlert>,
    pub edit_distance_from_previous: Option<f64>,
    #[serde(default)]
    pub resources_burned: u32,
    #[serde(default)]
    pub hilbert_bridge: Option<HilbertBridge>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct TopologicalInvariant {
    pub euler_char: i64,
    pub betti_1: usize,
    pub momentum_spectrum: Vec<f64>,
    pub winding_spectrum: Vec<f64>,
}
#[derive(Debug, Clone)]
pub struct ProblemVector {
    pub constraints: usize,
}
#[derive(Debug, Clone)]
pub struct GeneratedCode {
    pub variables: usize,
}
#[derive(Debug, Clone)]
pub struct GravitationalAnomaly {
    pub problem_dim: usize,
    pub code_dim: usize,
    pub excess_dimensions: usize,
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__epistemic_sieve.rs
