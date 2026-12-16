// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l096__physics_domain.rs bytes=46394 sha256=2c7302e49204ad05a32a85eedc6b9d969bbbe7dc3bb9f890f6a754904dbd60e2
//! --- yaml
//! title: physics
//! file_name: physics_domain.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l096/physics_domain.rs
//! lambda: L096
//! tower_address: ascent/lambdas/l096/physics_domain.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: b519d4eba428349076341ad4b9e65a019002235fe664fd6b09f0393b900935c4
//! version: 1
//! ---
//! # Physics Domain Types — Enriched Objects for the Categorical Pipeline
//!
//! Physics problems are NOT strings. They are typed objects in specific
//! categories. The domain classification determines:
//!
//! - Which invariant library to consult
//! - Which morphism family to select
//! - Which trap detectors to activate
//! - Which SBE thresholds to apply
//! - What solution shape to expect
//!
//! These types connect to the Hilbert/Boole/HoTT engines for enriched
//! validation: a QFT derivation expects different structural properties
//! than a general relativity proof or a quantum computing circuit.

use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// 0. Physical Invariants — first-class conservation laws
// ---------------------------------------------------------------------------

/// A physical invariant: a conserved quantity tied to a symmetry group.
///
/// This is NOT metadata. It is a structural constraint that the sieve
/// enforces. Every physics morphism must declare which invariants it
/// respects, and every solution must be validated against them.
///
/// From Noether's theorem: every continuous symmetry <-> conserved quantity.
/// We encode both sides so the system can validate solutions against
/// the symmetry structure of the problem, not just textual plausibility.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct PhysicalInvariant {
    /// Human-readable name (e.g., "energy conservation", "gauge invariance")
    pub name: String,
    /// The conserved quantity, if applicable
    pub conserved_quantity: Option<ConservedQuantity>,
    /// The symmetry group this invariant arises from
    pub symmetry_group: Option<SymmetryGroup>,
    /// Whether dimensional consistency has been verified
    pub dimensional_consistency: bool,
    /// The scale regime where this invariant applies
    pub scale_regime: ScaleRegime,
}

impl PhysicalInvariant {
    /// Create a new invariant with the minimum required fields.
    pub fn new(name: &str, regime: ScaleRegime) -> Self {
        Self {
            name: name.to_string(),
            conserved_quantity: None,
            symmetry_group: None,
            dimensional_consistency: false,
            scale_regime: regime,
        }
    }

    /// Builder: attach a conserved quantity.
    pub fn with_conserved(mut self, q: ConservedQuantity) -> Self {
        self.conserved_quantity = Some(q);
        self
    }

    /// Builder: attach a symmetry group.
    pub fn with_symmetry(mut self, g: SymmetryGroup) -> Self {
        self.symmetry_group = Some(g);
        self
    }

    /// Builder: mark dimensional consistency as verified.
    pub fn dimensionally_consistent(mut self) -> Self {
        self.dimensional_consistency = true;
        self
    }

    /// Whether this invariant applies in the given regime.
    /// `Unknown` regime matches everything (conservative: assume it applies).
    pub fn applies_in(&self, regime: &ScaleRegime) -> bool {
        matches!(self.scale_regime, ScaleRegime::Unknown)
            || matches!(regime, ScaleRegime::Unknown)
            || self.scale_regime == *regime
    }
}

/// Conserved quantity arising from a symmetry (Noether).
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum ConservedQuantity {
    Energy,
    Momentum,
    AngularMomentum,
    Charge,
    Lepton,
    Baryon,
    Color,
    Isospin,
    Probability,
    Unitarity,
    Causality,
    /// For quantities not in the standard list
    Other(String),
}

/// Symmetry group classification.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum SymmetryGroup {
    /// U(1) — electromagnetic gauge
    U1,
    /// SU(2) — weak isospin
    SU2,
    /// SU(3) — color gauge
    SU3,
    /// SU(2) x U(1) — electroweak
    SU2xU1,
    /// SU(3) x SU(2) x U(1) — Standard Model
    StandardModel,
    /// Lorentz group SO(3,1)
    Lorentz,
    /// Poincare group (Lorentz + translations)
    Poincare,
    /// Diffeomorphism invariance Diff(M)
    DiffM,
    /// Time translation symmetry
    TimeTranslation,
    /// Spatial translation symmetry
    SpaceTranslation,
    /// Rotational symmetry SO(3)
    SO3,
    /// Conformal symmetry
    Conformal,
    /// Supersymmetry
    SUSY,
    /// For groups not in the standard list
    Other(String),
}

/// Scale regime where an invariant or domain applies.
///
/// This prevents the most common LLM physics error: applying
/// quantum results at classical scales or vice versa.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum ScaleRegime {
    /// Newtonian mechanics, thermodynamics, classical E&M
    Classical,
    /// Non-relativistic quantum mechanics (Schrodinger, Heisenberg)
    Quantum,
    /// Relativistic (special or general)
    Relativistic,
    /// Quantum field theory (relativistic + quantum)
    QuantumField,
    /// Planck-scale physics (quantum gravity regime)
    Planck,
    /// Effective field theory (valid below cutoff)
    EffectiveField,
    /// Cosmological scales (FRW, de Sitter, inflation)
    Cosmological,
    /// Condensed matter (many-body, emergent)
    CondensedMatter,
    /// Unknown — triggers conservative invariant matching
    Unknown,
}

// ---------------------------------------------------------------------------
// 1. Physics Domain — where the problem lives
// ---------------------------------------------------------------------------

/// Physics domain classification.
///
/// This determines which invariant library and morphism family to use.
/// The `Unknown` variant triggers manifold confidence warnings — it means
/// the system acknowledges it lacks structural priors for the problem.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum PhysicsDomain {
    QuantumFieldTheory {
        subfield: QFTSubfield,
    },
    GeneralRelativity {
        regime: GRRegime,
    },
    QuantumGravity {
        approach: QGApproach,
    },
    StatisticalMechanics,
    CondensedMatter,
    QuantumComputing {
        gate_model: bool,
    },
    MathematicalPhysics {
        area: MathPhysArea,
    },
    /// For problems that cross domain boundaries
    Hybrid(Vec<PhysicsDomain>),
    /// Unknown — triggers manifold confidence warnings.
    /// From engine_design_document_v000:
    /// "likely out-of-manifold / epistemically novel / underdetermined"
    Unknown,
}

impl PhysicsDomain {
    /// The categorical source object name for this domain.
    /// Used in MorphismMeta construction.
    pub fn source_object(&self) -> String {
        match self {
            Self::QuantumFieldTheory { subfield } => format!("QFT::{:?}", subfield),
            Self::GeneralRelativity { regime } => format!("GR::{:?}", regime),
            Self::QuantumGravity { approach } => format!("QG::{:?}", approach),
            Self::StatisticalMechanics => "StatMech".into(),
            Self::CondensedMatter => "CondMat".into(),
            Self::QuantumComputing { gate_model } => {
                if *gate_model {
                    "QC::Gate".into()
                } else {
                    "QC::Measurement".into()
                }
            }
            Self::MathematicalPhysics { area } => format!("MathPhys::{:?}", area),
            Self::Hybrid(domains) => {
                let names: Vec<String> = domains.iter().map(|d| d.source_object()).collect();
                format!("Hybrid({})", names.join(" x "))
            }
            Self::Unknown => "Unknown".into(),
        }
    }

    /// The default set of physical invariants for this domain.
    ///
    /// These are the invariants that MUST hold for any solution in this domain.
    /// The Sieve validates outputs against these. A solution that violates
    /// a default invariant is rejected — no exceptions.
    pub fn default_invariants(&self) -> Vec<PhysicalInvariant> {
        let mut invariants = Vec::new();

        // Universal invariants (apply to all physics domains)
        invariants.push(
            PhysicalInvariant::new("energy conservation", ScaleRegime::Unknown)
                .with_conserved(ConservedQuantity::Energy)
                .with_symmetry(SymmetryGroup::TimeTranslation)
                .dimensionally_consistent(),
        );
        invariants.push(
            PhysicalInvariant::new("causality", ScaleRegime::Unknown)
                .with_conserved(ConservedQuantity::Causality),
        );

        // Domain-specific invariants
        match self {
            Self::QuantumFieldTheory { subfield } => {
                invariants.push(
                    PhysicalInvariant::new("unitarity", ScaleRegime::QuantumField)
                        .with_conserved(ConservedQuantity::Unitarity)
                        .with_symmetry(SymmetryGroup::Poincare)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("probability conservation", ScaleRegime::QuantumField)
                        .with_conserved(ConservedQuantity::Probability)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("Lorentz invariance", ScaleRegime::QuantumField)
                        .with_symmetry(SymmetryGroup::Lorentz)
                        .dimensionally_consistent(),
                );
                match subfield {
                    QFTSubfield::Perturbative | QFTSubfield::Effective => {
                        invariants.push(
                            PhysicalInvariant::new("gauge invariance", ScaleRegime::EffectiveField)
                                .with_symmetry(SymmetryGroup::StandardModel),
                        );
                    }
                    QFTSubfield::Conformal => {
                        invariants.push(
                            PhysicalInvariant::new(
                                "conformal invariance",
                                ScaleRegime::QuantumField,
                            )
                            .with_symmetry(SymmetryGroup::Conformal),
                        );
                    }
                    _ => {}
                }
            }
            Self::GeneralRelativity { .. } => {
                invariants.push(
                    PhysicalInvariant::new("diffeomorphism invariance", ScaleRegime::Relativistic)
                        .with_symmetry(SymmetryGroup::DiffM)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("equivalence principle", ScaleRegime::Relativistic)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("momentum conservation", ScaleRegime::Relativistic)
                        .with_conserved(ConservedQuantity::Momentum)
                        .with_symmetry(SymmetryGroup::SpaceTranslation)
                        .dimensionally_consistent(),
                );
            }
            Self::QuantumGravity { .. } => {
                // QG inherits from both QFT and GR — but we're conservative
                invariants.push(
                    PhysicalInvariant::new("unitarity", ScaleRegime::Planck)
                        .with_conserved(ConservedQuantity::Unitarity),
                );
                invariants.push(
                    PhysicalInvariant::new("background independence", ScaleRegime::Planck)
                        .with_symmetry(SymmetryGroup::DiffM),
                );
            }
            Self::StatisticalMechanics => {
                invariants.push(
                    PhysicalInvariant::new("entropy non-decrease", ScaleRegime::Classical)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("particle number conservation", ScaleRegime::Classical)
                        .dimensionally_consistent(),
                );
            }
            Self::CondensedMatter => {
                invariants.push(
                    PhysicalInvariant::new(
                        "probability conservation",
                        ScaleRegime::CondensedMatter,
                    )
                    .with_conserved(ConservedQuantity::Probability)
                    .dimensionally_consistent(),
                );
            }
            Self::QuantumComputing { .. } => {
                invariants.push(
                    PhysicalInvariant::new("unitarity", ScaleRegime::Quantum)
                        .with_conserved(ConservedQuantity::Unitarity)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("probability conservation", ScaleRegime::Quantum)
                        .with_conserved(ConservedQuantity::Probability)
                        .dimensionally_consistent(),
                );
            }
            Self::MathematicalPhysics { .. } => {
                // Math physics: minimal universal invariants only
            }
            Self::Hybrid(domains) => {
                // Union of all sub-domain invariants (deduplicated by name).
                // Universal invariants (energy conservation, causality) were already
                // added above, so seed the seen-set with them to avoid duplicates
                // from recursive default_invariants() calls.
                let mut seen: std::collections::HashSet<String> =
                    invariants.iter().map(|inv| inv.name.clone()).collect();
                {
                    let mut __iter = (domains).into_iter();
                    loop {
                        match __iter.next() {
                            Some(d) => {
                                let mut __iter = (d.default_invariants()).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(inv) => {
                                            if seen.insert(inv.name.clone()) {
                                                invariants.push(inv);
                                            }
                                        }
                                        None => break,
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
            }
            Self::Unknown => {
                // Unknown domain: only universal invariants (already added above)
            }
        }

        invariants
    }

    /// Whether this domain is well-characterized (in-manifold).
    /// Unknown and certain QG approaches are flagged as out-of-manifold.
    pub fn in_manifold(&self) -> bool {
        match self {
            Self::Unknown => false,
            Self::QuantumGravity { .. } => false, // Always out-of-manifold for now
            Self::Hybrid(domains) => domains.iter().all(|d| d.in_manifold()),
            _ => true,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum QFTSubfield {
    Perturbative,
    NonPerturbative,
    Lattice,
    Topological,
    Conformal,
    Effective,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum GRRegime {
    Weak,
    Strong,
    Cosmological,
    BlackHole,
    Gravitational,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum QGApproach {
    LoopQuantumGravity,
    StringTheory,
    CausalSetTheory,
    AsymptoticSafety,
    Other(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum MathPhysArea {
    DifferentialGeometry,
    AlgebraicTopology,
    RepresentationTheory,
    FunctionalAnalysis,
    CategoryTheory,
    NumberTheory,
    Other(String),
}

// ---------------------------------------------------------------------------
// 1b. Invariant Preservation Constraint (Audit Layer 1)
// ---------------------------------------------------------------------------

/// How a morphism's invariant preservation has been verified.
///
/// This is the OFFENSIVE constraint layer. Trap detectors are defensive
/// (reject after-the-fact). `ConservationCheck` is proactive — it requires
/// the morphism to PROVE it preserves fundamental invariants before acceptance.
///
/// From the audit: "A morphism could pass all 15 trap detectors by being
/// elegant and novel, while silently breaking Hermiticity."
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum ConservationCheck {
    /// Analytically provable — carries the derivation steps.
    Analytical(String),
    /// Numerically verified to within epsilon.
    Numerical { epsilon: f64, test_size: usize },
    /// Assumed without proof — allowed but fitness-penalized.
    Assumed,
    /// Violated — morphism is REJECTED immediately (severity 1.0).
    Violated(String),
    /// Not yet checked — awaiting verification.
    Unchecked,
}

impl ConservationCheck {
    pub fn is_violated(&self) -> bool {
        matches!(self, Self::Violated(_))
    }

    pub fn is_proven(&self) -> bool {
        matches!(self, Self::Analytical(_) | Self::Numerical { .. })
    }

    pub fn is_assumed(&self) -> bool {
        matches!(self, Self::Assumed)
    }
}

/// Invariant preservation constraint for FSP morphisms.
///
/// Every morphism claiming to address the Fermion Sign Problem must
/// declare how it handles the four fundamental invariants. Violation
/// of ANY invariant is a hard rejection (severity 1.0).
///
/// This is the "offensive" layer the audit identified as missing:
/// - Trap detectors catch bad output AFTER generation
/// - InvariantPreservationConstraint prevents invalid proposals BEFORE acceptance
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct InvariantPreservationConstraint {
    /// [H, rho] = 0 — Hamiltonian is Hermitian.
    pub hermiticity: ConservationCheck,
    /// e^{-iHt} is unitary — time evolution preserves probability.
    pub unitarity: ConservationCheck,
    /// {c_i, c_j dagger} = delta_ij — Canonical Anticommutation Relations.
    pub fermi_anticommutation: ConservationCheck,
    /// At least one [H, Q] = 0 — a conserved quantity exists.
    pub conservation_law: ConservationCheck,
    /// Domain-specific constraints (e.g., particle-hole symmetry for Hubbard).
    #[serde(default)]
    pub domain_constraints: Vec<DomainConstraint>,
}

/// A domain-specific physics constraint beyond the four fundamentals.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct DomainConstraint {
    pub name: String,
    pub check: ConservationCheck,
}

impl InvariantPreservationConstraint {
    /// Default: all checks unchecked (must be filled before acceptance).
    pub fn unchecked() -> Self {
        Self {
            hermiticity: ConservationCheck::Unchecked,
            unitarity: ConservationCheck::Unchecked,
            fermi_anticommutation: ConservationCheck::Unchecked,
            conservation_law: ConservationCheck::Unchecked,
            domain_constraints: Vec::new(),
        }
    }

    /// Are any fundamental invariants violated?
    pub fn has_violation(&self) -> bool {
        self.hermiticity.is_violated()
            || self.unitarity.is_violated()
            || self.fermi_anticommutation.is_violated()
            || self.conservation_law.is_violated()
            || self
                .domain_constraints
                .iter()
                .any(|c| c.check.is_violated())
    }

    /// Are ALL four fundamental invariants proven (analytical or numerical)?
    pub fn all_proven(&self) -> bool {
        self.hermiticity.is_proven()
            && self.unitarity.is_proven()
            && self.fermi_anticommutation.is_proven()
            && self.conservation_law.is_proven()
    }

    /// How many fundamental invariants are merely assumed (not proven)?
    pub fn assumed_count(&self) -> usize {
        [
            &self.hermiticity,
            &self.unitarity,
            &self.fermi_anticommutation,
            &self.conservation_law,
        ]
        .iter()
        .filter(|c| c.is_assumed())
        .count()
    }

    /// Collect all violation messages for diagnostics.
    pub fn violation_evidence(&self) -> Vec<String> {
        let mut evidence = Vec::new();
        let checks = [
            ("Hermiticity", &self.hermiticity),
            ("Unitarity", &self.unitarity),
            ("Fermi CAR", &self.fermi_anticommutation),
            ("Conservation law", &self.conservation_law),
        ];
        {
            let mut __iter = (&checks).into_iter();
            loop {
                match __iter.next() {
                    Some((name, check)) => {
                        if let ConservationCheck::Violated(msg) = check {
                            evidence.push(format!("{}: {}", name, msg));
                        }
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (&self.domain_constraints).into_iter();
            loop {
                match __iter.next() {
                    Some(dc) => {
                        if let ConservationCheck::Violated(msg) = &dc.check {
                            evidence.push(format!("{}: {}", dc.name, msg));
                        }
                    }
                    None => break,
                }
            }
        }
        evidence
    }
}

// ---------------------------------------------------------------------------
// 1c. Phase Context (Audit Layer 4)
// ---------------------------------------------------------------------------

/// Coupling strength regime for the physical system.
///
/// The FSP has a real phase transition in computational complexity.
/// A morphism that works at weak coupling may fail entirely at strong
/// coupling. This context tracks which regime the morphism assumes.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum CouplingRegime {
    /// U/t < 1 (perturbative regime)
    Weak,
    /// U/t approx 1 (crossover regime — hardest)
    Intermediate,
    /// U/t > 4 (Mott insulator / strongly correlated)
    Strong,
    /// Claims to work across all regimes (requires proof)
    Universal,
    /// Not specified — flag as incomplete
    Unspecified,
}

/// Lattice size regime.
///
/// "At dim=256, you cannot distinguish poly(N) from exp(N)."
/// — CRGR red team audit
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum LatticeSizeRegime {
    /// N <= 6 sites — exact diagonalization feasible, scaling claims unfalsifiable
    Small,
    /// N = 7-20 sites — intermediate, some scaling visible
    Medium,
    /// N > 20 sites — thermodynamic limit behavior becomes apparent
    Large,
    /// Claims to work at thermodynamic limit (requires scaling analysis)
    Thermodynamic,
    /// Not specified
    Unspecified,
}

/// Nodal structure assumptions.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum NodalStructure {
    /// No nodal assumptions (fully general)
    None,
    /// Fixed-node approximation (known nodes from trial wavefunction)
    FixedNode,
    /// Constrained-path (sign from trial wavefunction)
    ConstrainedPath,
    /// Exact nodal surface known (rare, specific cases only)
    ExactNodes,
    /// Not specified
    Unspecified,
}

/// Phase context: what physical regime a morphism operates in.
///
/// From the audit: "A beautiful solution for weak coupling that fails
/// at strong coupling will look like a general solution if you only
/// test in the weak-coupling regime."
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct PhaseContext {
    /// Coupling strength regime
    pub coupling_regime: CouplingRegime,
    /// Lattice size regime
    pub lattice_size_regime: LatticeSizeRegime,
    /// Hamiltonian family (e.g., "Hubbard", "t-J", "Extended Hubbard")
    pub hamiltonian_family: String,
    /// Nodal structure assumed
    pub nodal_assumptions: NodalStructure,
    /// Valid phase region description (if known)
    pub valid_phase_description: Option<String>,
    /// Minimum system size where claimed effect is distinguishable from noise
    pub falsifiability_floor: Option<usize>,
}

impl PhaseContext {
    /// Unspecified context — flag as incomplete.
    pub fn unspecified() -> Self {
        Self {
            coupling_regime: CouplingRegime::Unspecified,
            lattice_size_regime: LatticeSizeRegime::Unspecified,
            hamiltonian_family: String::new(),
            nodal_assumptions: NodalStructure::Unspecified,
            valid_phase_description: None,
            falsifiability_floor: None,
        }
    }

    /// Does this context claim universality without proof?
    pub fn claims_universality(&self) -> bool {
        matches!(self.coupling_regime, CouplingRegime::Universal)
            || matches!(self.lattice_size_regime, LatticeSizeRegime::Thermodynamic)
    }

    /// Is this context operating below the falsifiability floor?
    /// (i.e., testing on systems too small to distinguish poly from exp)
    pub fn below_falsifiability_floor(&self, test_size: usize) -> bool {
        self.falsifiability_floor
            .map(|floor| test_size < floor)
            .unwrap_or(false)
    }

    /// Is the context incomplete (any field unspecified)?
    pub fn is_incomplete(&self) -> bool {
        matches!(self.coupling_regime, CouplingRegime::Unspecified)
            || matches!(self.lattice_size_regime, LatticeSizeRegime::Unspecified)
            || self.hamiltonian_family.is_empty()
            || matches!(self.nodal_assumptions, NodalStructure::Unspecified)
    }
}

// ---------------------------------------------------------------------------
// 1d. Baseline Novelty Anchor (Audit Layer 5)
// ---------------------------------------------------------------------------

/// Anchors a morphism's claimed novelty to existing literature.
///
/// From the audit: "The system could converge on a framework that sounds
/// novel compared to its own history, but is actually a rediscovery of
/// 2015-era physics."
///
/// Every morphism claiming advancement must cite what it advances beyond.
/// If no baseline exists, the morphism is flagged as "potentially novel —
/// requires peer review."
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct BaselineNoveltyAnchor {
    /// The baseline method being improved upon (e.g., "AFQMC", "phaseless AFQMC")
    pub baseline_method: String,
    /// What the baseline already achieves
    pub baseline_capability: String,
    /// What this morphism claims to add
    pub claimed_addition: String,
    /// Can the claimed addition be falsified?
    pub is_falsifiable: bool,
    /// Literature reference (DOI, arXiv, or description)
    pub literature_anchor: Option<String>,
    /// Year of baseline (for staleness detection)
    pub baseline_year: Option<u16>,
}

impl BaselineNoveltyAnchor {
    /// Is this anchor complete enough for novelty validation?
    pub fn is_complete(&self) -> bool {
        !self.baseline_method.is_empty() && !self.claimed_addition.is_empty() && self.is_falsifiable
    }

    /// Is the baseline potentially stale (> 5 years old)?
    pub fn is_stale(&self, current_year: u16) -> bool {
        self.baseline_year
            .map(|y| current_year.saturating_sub(y) > 5)
            .unwrap_or(false)
    }
}

// ---------------------------------------------------------------------------
// 2. Solution Shape — what shape the answer should have
// ---------------------------------------------------------------------------

/// Solution type expectations — what shape the answer should have.
///
/// These connect to the enriched types (Hilbert, Boole, HoTT) for validation.
/// A solution must match its declared shape or be rejected.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum SolutionShape {
    /// A symbolic derivation chain (e.g., ward identity proof)
    SymbolicDerivation,
    /// A numeric solver with explicit input/output signature
    NumericSolver { signature: String },
    /// Combines symbolic reasoning with numeric computation
    Hybrid {
        symbolic_part: String,
        numeric_part: String,
    },
    /// A formal proof structure (can be validated via HoTT paths)
    ProofStructure,
    /// An executable function with known signature and test cases
    TestableFunction {
        input_type: String,
        output_type: String,
        test_cases: Vec<TestCase>,
    },
    /// An algorithm or protocol specification
    Algorithm { complexity_class: Option<String> },
}

impl SolutionShape {
    /// The categorical target object name for this shape.
    pub fn target_object(&self) -> String {
        match self {
            Self::SymbolicDerivation => "Derivation".into(),
            Self::NumericSolver { signature } => format!("Solver({})", signature),
            Self::Hybrid { .. } => "HybridSolution".into(),
            Self::ProofStructure => "Proof".into(),
            Self::TestableFunction {
                input_type,
                output_type,
                ..
            } => {
                format!("Fn({} -> {})", input_type, output_type)
            }
            Self::Algorithm { complexity_class } => match complexity_class {
                Some(cc) => format!("Algorithm({})", cc),
                None => "Algorithm".into(),
            },
        }
    }

    /// Whether this shape requires test cases.
    /// TestableFunction always does. Others don't, but it's encouraged.
    pub fn requires_tests(&self) -> bool {
        matches!(
            self,
            Self::TestableFunction { .. } | Self::NumericSolver { .. }
        )
    }
}

// ---------------------------------------------------------------------------
// 3. Test Cases — mandatory for testable outputs
// ---------------------------------------------------------------------------

/// A test case for a physics solution.
///
/// Tests are NOT optional. They are mandatory deliverables (Round 4).
/// A solution without tests is narrative, not knowledge.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct TestCase {
    /// Human-readable name
    pub name: String,
    /// Input value (JSON)
    pub input: serde_json::Value,
    /// Expected output value (JSON)
    pub expected: serde_json::Value,
    /// Numerical tolerance for comparison
    pub tolerance: f64,
    /// Which physical invariant this test validates (string key for backwards compat)
    pub invariant_checked: String,
    /// Typed invariant reference (optional, enriches the string key)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub invariant: Option<PhysicalInvariant>,
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_domain_source_object() {
        let qft = PhysicsDomain::QuantumFieldTheory {
            subfield: QFTSubfield::Perturbative,
        };
        assert_eq!(qft.source_object(), "QFT::Perturbative");

        let unknown = PhysicsDomain::Unknown;
        assert_eq!(unknown.source_object(), "Unknown");
    }

    #[test]
    fn test_in_manifold() {
        let qft = PhysicsDomain::QuantumFieldTheory {
            subfield: QFTSubfield::Perturbative,
        };
        assert!(qft.in_manifold());

        let qg = PhysicsDomain::QuantumGravity {
            approach: QGApproach::LoopQuantumGravity,
        };
        assert!(!qg.in_manifold());

        assert!(!PhysicsDomain::Unknown.in_manifold());
    }

    #[test]
    fn test_solution_shape_target_object() {
        let sym = SolutionShape::SymbolicDerivation;
        assert_eq!(sym.target_object(), "Derivation");

        let func = SolutionShape::TestableFunction {
            input_type: "Vec<f64>".into(),
            output_type: "f64".into(),
            test_cases: vec![],
        };
        assert_eq!(func.target_object(), "Fn(Vec<f64> -> f64)");
    }

    #[test]
    fn test_requires_tests() {
        assert!(SolutionShape::NumericSolver {
            signature: "f(x)".into()
        }
        .requires_tests());
        assert!(!SolutionShape::SymbolicDerivation.requires_tests());
    }
}

// ---------------------------------------------------------------------------
// 3. Manifold Assessment (The "Novelty Gate")
// ---------------------------------------------------------------------------

/// The result of assessing an output against the known solution manifold.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ManifoldAssessment {
    /// Is the output structurally similar to known solutions?
    pub in_distribution: bool,

    /// Distance to the nearest canonical invariant [0.0 (identical) - 1.0 (alien)]
    pub fidelity: f64,

    /// The nearest recognized pattern (e.g. "canonical_gr_solution")
    pub nearest_canonical: String,

    /// Confidence in the assessment [0.0 - 1.0]
    pub confidence: f64,

    /// The critical Limiting Case Check (Proposal 4)
    /// This is the "Hard Gate" for physics.
    #[serde(default)]
    pub limiting_cases: Vec<LimitingCaseResult>,
}

/// Result of checking a specific physical limit (e.g., hbar -> 0).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LimitingCaseResult {
    /// The limit being checked (e.g. "hbar -> 0 => GR")
    pub limit: String,
    /// Did the output satisfy the limit?
    pub passed: bool,
    /// Details (symbolic residue or error margin)
    pub details: String,
    /// The invariant this limit validates (optional, enriches the string)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub invariant: Option<PhysicalInvariant>,
}

impl ManifoldAssessment {
    /// Does this assessment contain a "Hard Failure" (physics violation)?
    pub fn has_limit_violation(&self) -> bool {
        self.limiting_cases.iter().any(|c| !c.passed)
    }

    /// Count how many limiting cases validate a specific invariant (by name).
    pub fn invariant_coverage(&self, invariant_name: &str) -> usize {
        self.limiting_cases
            .iter()
            .filter(|c| {
                c.passed
                    && c.invariant
                        .as_ref()
                        .map(|inv| inv.name == invariant_name)
                        .unwrap_or(false)
            })
            .count()
    }

    /// Check if ALL invariants from the domain's default set are covered
    /// by at least one passing limiting case. Returns the names of
    /// invariants that lack coverage.
    pub fn uncovered_invariants(&self, domain: &PhysicsDomain) -> Vec<String> {
        let required = domain.default_invariants();
        required
            .iter()
            .filter(|inv| self.invariant_coverage(&inv.name) == 0)
            .map(|inv| inv.name.clone())
            .collect()
    }

    /// Is this a high-value novelty candidate?
    /// (Divergent but valid)
    pub fn is_novelty_candidate(&self) -> bool {
        // Novelty MUST PROVE limiting case compliance.
        // Empty limiting cases means insufficient proof (or Python failure).
        // This closes the "Silence is Consent" exploit (Red Team Audit 2026-02-19).
        !self.in_distribution
            && !self.limiting_cases.is_empty()
            && !self.has_limit_violation()
            && self.confidence > 0.7
    }
}

#[cfg(test)]
mod manifold_tests {
    use super::*;

    #[test]
    fn novelty_requires_non_empty_limiting_cases() {
        let assessment = ManifoldAssessment {
            in_distribution: false,
            fidelity: 0.9,
            nearest_canonical: "test_canonical".to_string(),
            confidence: 0.95,
            limiting_cases: Vec::new(),
        };

        assert!(!assessment.is_novelty_candidate());
    }

    #[test]
    fn novelty_when_out_of_distribution_with_passing_limits_and_high_confidence() {
        let assessment = ManifoldAssessment {
            in_distribution: false,
            fidelity: 0.9,
            nearest_canonical: "test_canonical".to_string(),
            confidence: 0.95,
            limiting_cases: vec![LimitingCaseResult {
                limit: "test_limit".to_string(),
                passed: true,
                details: "ok".to_string(),
                invariant: None,
            }],
        };

        assert!(assessment.is_novelty_candidate());
    }

    #[test]
    fn non_novelty_when_any_limit_violated() {
        let assessment = ManifoldAssessment {
            in_distribution: false,
            fidelity: 0.9,
            nearest_canonical: "test_canonical".to_string(),
            confidence: 0.95,
            limiting_cases: vec![
                LimitingCaseResult {
                    limit: "test_limit1".to_string(),
                    passed: true,
                    details: "ok".to_string(),
                    invariant: None,
                },
                LimitingCaseResult {
                    limit: "test_limit2".to_string(),
                    passed: false,
                    details: "violation".to_string(),
                    invariant: None,
                },
            ],
        };

        assert!(!assessment.is_novelty_candidate());
    }

    // -- Invariant-centric tests --

    #[test]
    fn test_physical_invariant_builder() {
        let inv = PhysicalInvariant::new("energy conservation", ScaleRegime::Classical)
            .with_conserved(ConservedQuantity::Energy)
            .with_symmetry(SymmetryGroup::TimeTranslation)
            .dimensionally_consistent();

        assert_eq!(inv.name, "energy conservation");
        assert_eq!(inv.conserved_quantity, Some(ConservedQuantity::Energy));
        assert_eq!(inv.symmetry_group, Some(SymmetryGroup::TimeTranslation));
        assert!(inv.dimensional_consistency);
        assert_eq!(inv.scale_regime, ScaleRegime::Classical);
    }

    #[test]
    fn test_applies_in_regime() {
        let classical = PhysicalInvariant::new("Newton", ScaleRegime::Classical);
        let quantum = PhysicalInvariant::new("Schrodinger", ScaleRegime::Quantum);
        let universal = PhysicalInvariant::new("causality", ScaleRegime::Unknown);

        // Exact match
        assert!(classical.applies_in(&ScaleRegime::Classical));
        assert!(!classical.applies_in(&ScaleRegime::Quantum));

        // Unknown matches everything (conservative)
        assert!(universal.applies_in(&ScaleRegime::Classical));
        assert!(universal.applies_in(&ScaleRegime::Planck));

        // Querying with Unknown regime matches everything
        assert!(quantum.applies_in(&ScaleRegime::Unknown));
    }

    #[test]
    fn test_qft_default_invariants() {
        let qft = PhysicsDomain::QuantumFieldTheory {
            subfield: QFTSubfield::Perturbative,
        };
        let invs = qft.default_invariants();

        let names: Vec<&str> = invs.iter().map(|i| i.name.as_str()).collect();

        // Must include universal invariants
        assert!(names.contains(&"energy conservation"));
        assert!(names.contains(&"causality"));

        // Must include QFT-specific invariants
        assert!(names.contains(&"unitarity"));
        assert!(names.contains(&"Lorentz invariance"));
        assert!(names.contains(&"probability conservation"));

        // Perturbative QFT includes gauge invariance
        assert!(names.contains(&"gauge invariance"));
    }

    #[test]
    fn test_gr_default_invariants() {
        let gr = PhysicsDomain::GeneralRelativity {
            regime: GRRegime::BlackHole,
        };
        let invs = gr.default_invariants();

        let names: Vec<&str> = invs.iter().map(|i| i.name.as_str()).collect();

        assert!(names.contains(&"diffeomorphism invariance"));
        assert!(names.contains(&"equivalence principle"));
        assert!(names.contains(&"momentum conservation"));
    }

    #[test]
    fn test_unknown_domain_minimal_invariants() {
        let unknown = PhysicsDomain::Unknown;
        let invs = unknown.default_invariants();

        // Only universal invariants
        assert_eq!(invs.len(), 2);
        let names: Vec<&str> = invs.iter().map(|i| i.name.as_str()).collect();
        assert!(names.contains(&"energy conservation"));
        assert!(names.contains(&"causality"));
    }

    #[test]
    fn test_hybrid_deduplicates_invariants() {
        let hybrid = PhysicsDomain::Hybrid(vec![
            PhysicsDomain::StatisticalMechanics,
            PhysicsDomain::CondensedMatter,
        ]);
        let invs = hybrid.default_invariants();

        // "energy conservation" and "causality" should appear only once each
        let energy_count = invs
            .iter()
            .filter(|i| i.name == "energy conservation")
            .count();
        assert_eq!(energy_count, 1);
    }

    #[test]
    fn test_invariant_coverage() {
        let unitarity_inv = PhysicalInvariant::new("unitarity", ScaleRegime::QuantumField)
            .with_conserved(ConservedQuantity::Unitarity);

        let assessment = ManifoldAssessment {
            in_distribution: true,
            fidelity: 0.9,
            nearest_canonical: "canonical".to_string(),
            confidence: 0.9,
            limiting_cases: vec![
                LimitingCaseResult {
                    limit: "hbar->0".to_string(),
                    passed: true,
                    details: "ok".to_string(),
                    invariant: Some(unitarity_inv),
                },
                LimitingCaseResult {
                    limit: "c->inf".to_string(),
                    passed: true,
                    details: "ok".to_string(),
                    invariant: None,
                },
            ],
        };

        assert_eq!(assessment.invariant_coverage("unitarity"), 1);
        assert_eq!(assessment.invariant_coverage("causality"), 0);
    }

    #[test]
    fn test_uncovered_invariants() {
        let domain = PhysicsDomain::Unknown; // Only energy + causality

        let assessment = ManifoldAssessment {
            in_distribution: true,
            fidelity: 0.9,
            nearest_canonical: "canonical".to_string(),
            confidence: 0.9,
            limiting_cases: vec![LimitingCaseResult {
                limit: "energy check".to_string(),
                passed: true,
                details: "ok".to_string(),
                invariant: Some(
                    PhysicalInvariant::new("energy conservation", ScaleRegime::Unknown)
                        .with_conserved(ConservedQuantity::Energy),
                ),
            }],
        };

        let uncovered = assessment.uncovered_invariants(&domain);
        // "causality" should be uncovered
        assert!(uncovered.contains(&"causality".to_string()));
        // "energy conservation" is covered
        assert!(!uncovered.contains(&"energy conservation".to_string()));
    }

    #[test]
    fn test_invariant_serde_roundtrip() {
        let inv = PhysicalInvariant::new("gauge invariance", ScaleRegime::QuantumField)
            .with_conserved(ConservedQuantity::Charge)
            .with_symmetry(SymmetryGroup::U1)
            .dimensionally_consistent();

        let json = serde_json::to_string(&inv).unwrap();
        let restored: PhysicalInvariant = serde_json::from_str(&json).unwrap();
        assert_eq!(inv, restored);
    }

    #[test]
    fn test_scale_regime_serde() {
        let regimes = vec![
            ScaleRegime::Classical,
            ScaleRegime::Quantum,
            ScaleRegime::Planck,
            ScaleRegime::EffectiveField,
            ScaleRegime::Unknown,
        ];
        {
            let mut __iter = (regimes).into_iter();
            loop {
                match __iter.next() {
                    Some(r) => {
                        let json = serde_json::to_string(&r).unwrap();
                        let restored: ScaleRegime = serde_json::from_str(&json).unwrap();
                        assert_eq!(r, restored);
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l096__physics_domain.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__physics_domain.rs bytes=31045 sha256=794f583da820a5e218e4fcf063e357cab8ca74f8a426b20608edce62a59b89c7

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct PhysicalInvariant {
    pub name: String,
    pub conserved_quantity: Option<ConservedQuantity>,
    pub symmetry_group: Option<SymmetryGroup>,
    pub dimensional_consistency: bool,
    pub scale_regime: ScaleRegime,
}

impl PhysicalInvariant {
    pub fn new(name: &str, regime: ScaleRegime) -> Self {
        Self {
            name: name.to_string(),
            conserved_quantity: None,
            symmetry_group: None,
            dimensional_consistency: false,
            scale_regime: regime,
        }
    }

    pub fn with_conserved(mut self, q: ConservedQuantity) -> Self {
        self.conserved_quantity = Some(q);
        self
    }

    pub fn with_symmetry(mut self, g: SymmetryGroup) -> Self {
        self.symmetry_group = Some(g);
        self
    }

    pub fn dimensionally_consistent(mut self) -> Self {
        self.dimensional_consistency = true;
        self
    }

    pub fn applies_in(&self, regime: &ScaleRegime) -> bool {
        matches!(self.scale_regime, ScaleRegime::Unknown)
            || matches!(regime, ScaleRegime::Unknown)
            || self.scale_regime == *regime
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum ConservedQuantity {
    Energy,
    Momentum,
    AngularMomentum,
    Charge,
    Lepton,
    Baryon,
    Color,
    Isospin,
    Probability,
    Unitarity,
    Causality,
    Other(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum SymmetryGroup {
    U1,
    SU2,
    SU3,
    SU2xU1,
    StandardModel,
    Lorentz,
    Poincare,
    DiffM,
    TimeTranslation,
    SpaceTranslation,
    SO3,
    Conformal,
    SUSY,
    Other(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum ScaleRegime {
    Classical,
    Quantum,
    Relativistic,
    QuantumField,
    Planck,
    EffectiveField,
    Cosmological,
    CondensedMatter,
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum PhysicsDomain {
    QuantumFieldTheory {
        subfield: QFTSubfield,
    },
    GeneralRelativity {
        regime: GRRegime,
    },
    QuantumGravity {
        approach: QGApproach,
    },
    StatisticalMechanics,
    CondensedMatter,
    QuantumComputing {
        gate_model: bool,
    },
    MathematicalPhysics {
        area: MathPhysArea,
    },
    Hybrid(Vec<PhysicsDomain>),
    Unknown,
}

impl PhysicsDomain {
    pub fn source_object(&self) -> String {
        match self {
            Self::QuantumFieldTheory { subfield } => format!("QFT::{:?}", subfield),
            Self::GeneralRelativity { regime } => format!("GR::{:?}", regime),
            Self::QuantumGravity { approach } => format!("QG::{:?}", approach),
            Self::StatisticalMechanics => "StatMech".into(),
            Self::CondensedMatter => "CondMat".into(),
            Self::QuantumComputing { gate_model } => {
                if *gate_model {
                    "QC::Gate".into()
                } else {
                    "QC::Measurement".into()
                }
            }
            Self::MathematicalPhysics { area } => format!("MathPhys::{:?}", area),
            Self::Hybrid(domains) => {
                let names: Vec<String> = domains.iter().map(|d| d.source_object()).collect();
                format!("Hybrid({})", names.join(" x "))
            }
            Self::Unknown => "Unknown".into(),
        }
    }

    pub fn default_invariants(&self) -> Vec<PhysicalInvariant> {
        let mut invariants = Vec::new();

        invariants.push(
            PhysicalInvariant::new("energy conservation", ScaleRegime::Unknown)
                .with_conserved(ConservedQuantity::Energy)
                .with_symmetry(SymmetryGroup::TimeTranslation)
                .dimensionally_consistent(),
        );
        invariants.push(
            PhysicalInvariant::new("causality", ScaleRegime::Unknown)
                .with_conserved(ConservedQuantity::Causality),
        );

        match self {
            Self::QuantumFieldTheory { subfield } => {
                invariants.push(
                    PhysicalInvariant::new("unitarity", ScaleRegime::QuantumField)
                        .with_conserved(ConservedQuantity::Unitarity)
                        .with_symmetry(SymmetryGroup::Poincare)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("probability conservation", ScaleRegime::QuantumField)
                        .with_conserved(ConservedQuantity::Probability)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("Lorentz invariance", ScaleRegime::QuantumField)
                        .with_symmetry(SymmetryGroup::Lorentz)
                        .dimensionally_consistent(),
                );
                match subfield {
                    QFTSubfield::Perturbative | QFTSubfield::Effective => {
                        invariants.push(
                            PhysicalInvariant::new("gauge invariance", ScaleRegime::EffectiveField)
                                .with_symmetry(SymmetryGroup::StandardModel),
                        );
                    }
                    QFTSubfield::Conformal => {
                        invariants.push(
                            PhysicalInvariant::new(
                                "conformal invariance",
                                ScaleRegime::QuantumField,
                            )
                            .with_symmetry(SymmetryGroup::Conformal),
                        );
                    }
                    _ => {}
                }
            }
            Self::GeneralRelativity { .. } => {
                invariants.push(
                    PhysicalInvariant::new("diffeomorphism invariance", ScaleRegime::Relativistic)
                        .with_symmetry(SymmetryGroup::DiffM)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("equivalence principle", ScaleRegime::Relativistic)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("momentum conservation", ScaleRegime::Relativistic)
                        .with_conserved(ConservedQuantity::Momentum)
                        .with_symmetry(SymmetryGroup::SpaceTranslation)
                        .dimensionally_consistent(),
                );
            }
            Self::QuantumGravity { .. } => {
                invariants.push(
                    PhysicalInvariant::new("unitarity", ScaleRegime::Planck)
                        .with_conserved(ConservedQuantity::Unitarity),
                );
                invariants.push(
                    PhysicalInvariant::new("background independence", ScaleRegime::Planck)
                        .with_symmetry(SymmetryGroup::DiffM),
                );
            }
            Self::StatisticalMechanics => {
                invariants.push(
                    PhysicalInvariant::new("entropy non-decrease", ScaleRegime::Classical)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("particle number conservation", ScaleRegime::Classical)
                        .dimensionally_consistent(),
                );
            }
            Self::CondensedMatter => {
                invariants.push(
                    PhysicalInvariant::new(
                        "probability conservation",
                        ScaleRegime::CondensedMatter,
                    )
                    .with_conserved(ConservedQuantity::Probability)
                    .dimensionally_consistent(),
                );
            }
            Self::QuantumComputing { .. } => {
                invariants.push(
                    PhysicalInvariant::new("unitarity", ScaleRegime::Quantum)
                        .with_conserved(ConservedQuantity::Unitarity)
                        .dimensionally_consistent(),
                );
                invariants.push(
                    PhysicalInvariant::new("probability conservation", ScaleRegime::Quantum)
                        .with_conserved(ConservedQuantity::Probability)
                        .dimensionally_consistent(),
                );
            }
            Self::MathematicalPhysics { .. } => {
            }
            Self::Hybrid(domains) => {
                let mut seen: std::collections::HashSet<String> =
                    invariants.iter().map(|inv| inv.name.clone()).collect();
                {
                    let mut __iter = (domains).into_iter();
                    loop {
                        match __iter.next() {
                            Some(d) => {
                                let mut __iter = (d.default_invariants()).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(inv) => {
                                            if seen.insert(inv.name.clone()) {
                                                invariants.push(inv);
                                            }
                                        }
                                        None => break,
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
            }
            Self::Unknown => {
            }
        }

        invariants
    }

    pub fn in_manifold(&self) -> bool {
        match self {
            Self::Unknown => false,
            Self::QuantumGravity { .. } => false, // Always out-of-manifold for now
            Self::Hybrid(domains) => domains.iter().all(|d| d.in_manifold()),
            _ => true,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum QFTSubfield {
    Perturbative,
    NonPerturbative,
    Lattice,
    Topological,
    Conformal,
    Effective,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum GRRegime {
    Weak,
    Strong,
    Cosmological,
    BlackHole,
    Gravitational,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum QGApproach {
    LoopQuantumGravity,
    StringTheory,
    CausalSetTheory,
    AsymptoticSafety,
    Other(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum MathPhysArea {
    DifferentialGeometry,
    AlgebraicTopology,
    RepresentationTheory,
    FunctionalAnalysis,
    CategoryTheory,
    NumberTheory,
    Other(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum ConservationCheck {
    Analytical(String),
    Numerical { epsilon: f64, test_size: usize },
    Assumed,
    Violated(String),
    Unchecked,
}

impl ConservationCheck {
    pub fn is_violated(&self) -> bool {
        matches!(self, Self::Violated(_))
    }

    pub fn is_proven(&self) -> bool {
        matches!(self, Self::Analytical(_) | Self::Numerical { .. })
    }

    pub fn is_assumed(&self) -> bool {
        matches!(self, Self::Assumed)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct InvariantPreservationConstraint {
    pub hermiticity: ConservationCheck,
    pub unitarity: ConservationCheck,
    pub fermi_anticommutation: ConservationCheck,
    pub conservation_law: ConservationCheck,
    #[serde(default)]
    pub domain_constraints: Vec<DomainConstraint>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct DomainConstraint {
    pub name: String,
    pub check: ConservationCheck,
}

impl InvariantPreservationConstraint {
    pub fn unchecked() -> Self {
        Self {
            hermiticity: ConservationCheck::Unchecked,
            unitarity: ConservationCheck::Unchecked,
            fermi_anticommutation: ConservationCheck::Unchecked,
            conservation_law: ConservationCheck::Unchecked,
            domain_constraints: Vec::new(),
        }
    }

    pub fn has_violation(&self) -> bool {
        self.hermiticity.is_violated()
            || self.unitarity.is_violated()
            || self.fermi_anticommutation.is_violated()
            || self.conservation_law.is_violated()
            || self
                .domain_constraints
                .iter()
                .any(|c| c.check.is_violated())
    }

    pub fn all_proven(&self) -> bool {
        self.hermiticity.is_proven()
            && self.unitarity.is_proven()
            && self.fermi_anticommutation.is_proven()
            && self.conservation_law.is_proven()
    }

    pub fn assumed_count(&self) -> usize {
        [
            &self.hermiticity,
            &self.unitarity,
            &self.fermi_anticommutation,
            &self.conservation_law,
        ]
        .iter()
        .filter(|c| c.is_assumed())
        .count()
    }

    pub fn violation_evidence(&self) -> Vec<String> {
        let mut evidence = Vec::new();
        let checks = [
            ("Hermiticity", &self.hermiticity),
            ("Unitarity", &self.unitarity),
            ("Fermi CAR", &self.fermi_anticommutation),
            ("Conservation law", &self.conservation_law),
        ];
        {
            let mut __iter = (&checks).into_iter();
            loop {
                match __iter.next() {
                    Some((name, check)) => {
                        if let ConservationCheck::Violated(msg) = check {
                            evidence.push(format!("{}: {}", name, msg));
                        }
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (&self.domain_constraints).into_iter();
            loop {
                match __iter.next() {
                    Some(dc) => {
                        if let ConservationCheck::Violated(msg) = &dc.check {
                            evidence.push(format!("{}: {}", dc.name, msg));
                        }
                    }
                    None => break,
                }
            }
        }
        evidence
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum CouplingRegime {
    Weak,
    Intermediate,
    Strong,
    Universal,
    Unspecified,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum LatticeSizeRegime {
    Small,
    Medium,
    Large,
    Thermodynamic,
    Unspecified,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum NodalStructure {
    None,
    FixedNode,
    ConstrainedPath,
    ExactNodes,
    Unspecified,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct PhaseContext {
    pub coupling_regime: CouplingRegime,
    pub lattice_size_regime: LatticeSizeRegime,
    pub hamiltonian_family: String,
    pub nodal_assumptions: NodalStructure,
    pub valid_phase_description: Option<String>,
    pub falsifiability_floor: Option<usize>,
}

impl PhaseContext {
    pub fn unspecified() -> Self {
        Self {
            coupling_regime: CouplingRegime::Unspecified,
            lattice_size_regime: LatticeSizeRegime::Unspecified,
            hamiltonian_family: String::new(),
            nodal_assumptions: NodalStructure::Unspecified,
            valid_phase_description: None,
            falsifiability_floor: None,
        }
    }

    pub fn claims_universality(&self) -> bool {
        matches!(self.coupling_regime, CouplingRegime::Universal)
            || matches!(self.lattice_size_regime, LatticeSizeRegime::Thermodynamic)
    }

    pub fn below_falsifiability_floor(&self, test_size: usize) -> bool {
        self.falsifiability_floor
            .map(|floor| test_size < floor)
            .unwrap_or(false)
    }

    pub fn is_incomplete(&self) -> bool {
        matches!(self.coupling_regime, CouplingRegime::Unspecified)
            || matches!(self.lattice_size_regime, LatticeSizeRegime::Unspecified)
            || self.hamiltonian_family.is_empty()
            || matches!(self.nodal_assumptions, NodalStructure::Unspecified)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct BaselineNoveltyAnchor {
    pub baseline_method: String,
    pub baseline_capability: String,
    pub claimed_addition: String,
    pub is_falsifiable: bool,
    pub literature_anchor: Option<String>,
    pub baseline_year: Option<u16>,
}

impl BaselineNoveltyAnchor {
    pub fn is_complete(&self) -> bool {
        !self.baseline_method.is_empty() && !self.claimed_addition.is_empty() && self.is_falsifiable
    }

    pub fn is_stale(&self, current_year: u16) -> bool {
        self.baseline_year
            .map(|y| current_year.saturating_sub(y) > 5)
            .unwrap_or(false)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum SolutionShape {
    SymbolicDerivation,
    NumericSolver { signature: String },
    Hybrid {
        symbolic_part: String,
        numeric_part: String,
    },
    ProofStructure,
    TestableFunction {
        input_type: String,
        output_type: String,
        test_cases: Vec<TestCase>,
    },
    Algorithm { complexity_class: Option<String> },
}

impl SolutionShape {
    pub fn target_object(&self) -> String {
        match self {
            Self::SymbolicDerivation => "Derivation".into(),
            Self::NumericSolver { signature } => format!("Solver({})", signature),
            Self::Hybrid { .. } => "HybridSolution".into(),
            Self::ProofStructure => "Proof".into(),
            Self::TestableFunction {
                input_type,
                output_type,
                ..
            } => {
                format!("Fn({} -> {})", input_type, output_type)
            }
            Self::Algorithm { complexity_class } => match complexity_class {
                Some(cc) => format!("Algorithm({})", cc),
                None => "Algorithm".into(),
            },
        }
    }

    pub fn requires_tests(&self) -> bool {
        matches!(
            self,
            Self::TestableFunction { .. } | Self::NumericSolver { .. }
        )
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct TestCase {
    pub name: String,
    pub input: serde_json::Value,
    pub expected: serde_json::Value,
    pub tolerance: f64,
    pub invariant_checked: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub invariant: Option<PhysicalInvariant>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_domain_source_object() {
        let qft = PhysicsDomain::QuantumFieldTheory {
            subfield: QFTSubfield::Perturbative,
        };
        assert_eq!(qft.source_object(), "QFT::Perturbative");

        let unknown = PhysicsDomain::Unknown;
        assert_eq!(unknown.source_object(), "Unknown");
    }

    #[test]
    fn test_in_manifold() {
        let qft = PhysicsDomain::QuantumFieldTheory {
            subfield: QFTSubfield::Perturbative,
        };
        assert!(qft.in_manifold());

        let qg = PhysicsDomain::QuantumGravity {
            approach: QGApproach::LoopQuantumGravity,
        };
        assert!(!qg.in_manifold());

        assert!(!PhysicsDomain::Unknown.in_manifold());
    }

    #[test]
    fn test_solution_shape_target_object() {
        let sym = SolutionShape::SymbolicDerivation;
        assert_eq!(sym.target_object(), "Derivation");

        let func = SolutionShape::TestableFunction {
            input_type: "Vec<f64>".into(),
            output_type: "f64".into(),
            test_cases: vec![],
        };
        assert_eq!(func.target_object(), "Fn(Vec<f64> -> f64)");
    }

    #[test]
    fn test_requires_tests() {
        assert!(SolutionShape::NumericSolver {
            signature: "f(x)".into()
        }
        .requires_tests());
        assert!(!SolutionShape::SymbolicDerivation.requires_tests());
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ManifoldAssessment {
    pub in_distribution: bool,

    pub fidelity: f64,

    pub nearest_canonical: String,

    pub confidence: f64,

    #[serde(default)]
    pub limiting_cases: Vec<LimitingCaseResult>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LimitingCaseResult {
    pub limit: String,
    pub passed: bool,
    pub details: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub invariant: Option<PhysicalInvariant>,
}

impl ManifoldAssessment {
    pub fn has_limit_violation(&self) -> bool {
        self.limiting_cases.iter().any(|c| !c.passed)
    }

    pub fn invariant_coverage(&self, invariant_name: &str) -> usize {
        self.limiting_cases
            .iter()
            .filter(|c| {
                c.passed
                    && c.invariant
                        .as_ref()
                        .map(|inv| inv.name == invariant_name)
                        .unwrap_or(false)
            })
            .count()
    }

    pub fn uncovered_invariants(&self, domain: &PhysicsDomain) -> Vec<String> {
        let required = domain.default_invariants();
        required
            .iter()
            .filter(|inv| self.invariant_coverage(&inv.name) == 0)
            .map(|inv| inv.name.clone())
            .collect()
    }

    pub fn is_novelty_candidate(&self) -> bool {
        !self.in_distribution
            && !self.limiting_cases.is_empty()
            && !self.has_limit_violation()
            && self.confidence > 0.7
    }
}

#[cfg(test)]
mod manifold_tests {
    use super::*;

    #[test]
    fn novelty_requires_non_empty_limiting_cases() {
        let assessment = ManifoldAssessment {
            in_distribution: false,
            fidelity: 0.9,
            nearest_canonical: "test_canonical".to_string(),
            confidence: 0.95,
            limiting_cases: Vec::new(),
        };

        assert!(!assessment.is_novelty_candidate());
    }

    #[test]
    fn novelty_when_out_of_distribution_with_passing_limits_and_high_confidence() {
        let assessment = ManifoldAssessment {
            in_distribution: false,
            fidelity: 0.9,
            nearest_canonical: "test_canonical".to_string(),
            confidence: 0.95,
            limiting_cases: vec![LimitingCaseResult {
                limit: "test_limit".to_string(),
                passed: true,
                details: "ok".to_string(),
                invariant: None,
            }],
        };

        assert!(assessment.is_novelty_candidate());
    }

    #[test]
    fn non_novelty_when_any_limit_violated() {
        let assessment = ManifoldAssessment {
            in_distribution: false,
            fidelity: 0.9,
            nearest_canonical: "test_canonical".to_string(),
            confidence: 0.95,
            limiting_cases: vec![
                LimitingCaseResult {
                    limit: "test_limit1".to_string(),
                    passed: true,
                    details: "ok".to_string(),
                    invariant: None,
                },
                LimitingCaseResult {
                    limit: "test_limit2".to_string(),
                    passed: false,
                    details: "violation".to_string(),
                    invariant: None,
                },
            ],
        };

        assert!(!assessment.is_novelty_candidate());
    }

    #[test]
    fn test_physical_invariant_builder() {
        let inv = PhysicalInvariant::new("energy conservation", ScaleRegime::Classical)
            .with_conserved(ConservedQuantity::Energy)
            .with_symmetry(SymmetryGroup::TimeTranslation)
            .dimensionally_consistent();

        assert_eq!(inv.name, "energy conservation");
        assert_eq!(inv.conserved_quantity, Some(ConservedQuantity::Energy));
        assert_eq!(inv.symmetry_group, Some(SymmetryGroup::TimeTranslation));
        assert!(inv.dimensional_consistency);
        assert_eq!(inv.scale_regime, ScaleRegime::Classical);
    }

    #[test]
    fn test_applies_in_regime() {
        let classical = PhysicalInvariant::new("Newton", ScaleRegime::Classical);
        let quantum = PhysicalInvariant::new("Schrodinger", ScaleRegime::Quantum);
        let universal = PhysicalInvariant::new("causality", ScaleRegime::Unknown);

        assert!(classical.applies_in(&ScaleRegime::Classical));
        assert!(!classical.applies_in(&ScaleRegime::Quantum));

        assert!(universal.applies_in(&ScaleRegime::Classical));
        assert!(universal.applies_in(&ScaleRegime::Planck));

        assert!(quantum.applies_in(&ScaleRegime::Unknown));
    }

    #[test]
    fn test_qft_default_invariants() {
        let qft = PhysicsDomain::QuantumFieldTheory {
            subfield: QFTSubfield::Perturbative,
        };
        let invs = qft.default_invariants();

        let names: Vec<&str> = invs.iter().map(|i| i.name.as_str()).collect();

        assert!(names.contains(&"energy conservation"));
        assert!(names.contains(&"causality"));

        assert!(names.contains(&"unitarity"));
        assert!(names.contains(&"Lorentz invariance"));
        assert!(names.contains(&"probability conservation"));

        assert!(names.contains(&"gauge invariance"));
    }

    #[test]
    fn test_gr_default_invariants() {
        let gr = PhysicsDomain::GeneralRelativity {
            regime: GRRegime::BlackHole,
        };
        let invs = gr.default_invariants();

        let names: Vec<&str> = invs.iter().map(|i| i.name.as_str()).collect();

        assert!(names.contains(&"diffeomorphism invariance"));
        assert!(names.contains(&"equivalence principle"));
        assert!(names.contains(&"momentum conservation"));
    }

    #[test]
    fn test_unknown_domain_minimal_invariants() {
        let unknown = PhysicsDomain::Unknown;
        let invs = unknown.default_invariants();

        assert_eq!(invs.len(), 2);
        let names: Vec<&str> = invs.iter().map(|i| i.name.as_str()).collect();
        assert!(names.contains(&"energy conservation"));
        assert!(names.contains(&"causality"));
    }

    #[test]
    fn test_hybrid_deduplicates_invariants() {
        let hybrid = PhysicsDomain::Hybrid(vec![
            PhysicsDomain::StatisticalMechanics,
            PhysicsDomain::CondensedMatter,
        ]);
        let invs = hybrid.default_invariants();

        let energy_count = invs
            .iter()
            .filter(|i| i.name == "energy conservation")
            .count();
        assert_eq!(energy_count, 1);
    }

    #[test]
    fn test_invariant_coverage() {
        let unitarity_inv = PhysicalInvariant::new("unitarity", ScaleRegime::QuantumField)
            .with_conserved(ConservedQuantity::Unitarity);

        let assessment = ManifoldAssessment {
            in_distribution: true,
            fidelity: 0.9,
            nearest_canonical: "canonical".to_string(),
            confidence: 0.9,
            limiting_cases: vec![
                LimitingCaseResult {
                    limit: "hbar->0".to_string(),
                    passed: true,
                    details: "ok".to_string(),
                    invariant: Some(unitarity_inv),
                },
                LimitingCaseResult {
                    limit: "c->inf".to_string(),
                    passed: true,
                    details: "ok".to_string(),
                    invariant: None,
                },
            ],
        };

        assert_eq!(assessment.invariant_coverage("unitarity"), 1);
        assert_eq!(assessment.invariant_coverage("causality"), 0);
    }

    #[test]
    fn test_uncovered_invariants() {
        let domain = PhysicsDomain::Unknown; // Only energy + causality

        let assessment = ManifoldAssessment {
            in_distribution: true,
            fidelity: 0.9,
            nearest_canonical: "canonical".to_string(),
            confidence: 0.9,
            limiting_cases: vec![LimitingCaseResult {
                limit: "energy check".to_string(),
                passed: true,
                details: "ok".to_string(),
                invariant: Some(
                    PhysicalInvariant::new("energy conservation", ScaleRegime::Unknown)
                        .with_conserved(ConservedQuantity::Energy),
                ),
            }],
        };

        let uncovered = assessment.uncovered_invariants(&domain);
        assert!(uncovered.contains(&"causality".to_string()));
        assert!(!uncovered.contains(&"energy conservation".to_string()));
    }

    #[test]
    fn test_invariant_serde_roundtrip() {
        let inv = PhysicalInvariant::new("gauge invariance", ScaleRegime::QuantumField)
            .with_conserved(ConservedQuantity::Charge)
            .with_symmetry(SymmetryGroup::U1)
            .dimensionally_consistent();

        let json = serde_json::to_string(&inv).unwrap();
        let restored: PhysicalInvariant = serde_json::from_str(&json).unwrap();
        assert_eq!(inv, restored);
    }

    #[test]
    fn test_scale_regime_serde() {
        let regimes = vec![
            ScaleRegime::Classical,
            ScaleRegime::Quantum,
            ScaleRegime::Planck,
            ScaleRegime::EffectiveField,
            ScaleRegime::Unknown,
        ];
        {
            let mut __iter = (regimes).into_iter();
            loop {
                match __iter.next() {
                    Some(r) => {
                        let json = serde_json::to_string(&r).unwrap();
                        let restored: ScaleRegime = serde_json::from_str(&json).unwrap();
                        assert_eq!(r, restored);
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__physics_domain.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__physics_domain.rs bytes=5217 sha256=59b46b1e1ade8cf3e608a3a585b009fda432e4878223e4ddaaadc3f6d4e7853f
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct PhysicalInvariant {
    pub name: String,
    pub conserved_quantity: Option<ConservedQuantity>,
    pub symmetry_group: Option<SymmetryGroup>,
    pub dimensional_consistency: bool,
    pub scale_regime: ScaleRegime,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum ConservedQuantity {
    Energy,
    Momentum,
    AngularMomentum,
    Charge,
    Lepton,
    Baryon,
    Color,
    Isospin,
    Probability,
    Unitarity,
    Causality,
    Other(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum SymmetryGroup {
    U1,
    SU2,
    SU3,
    SU2xU1,
    StandardModel,
    Lorentz,
    Poincare,
    DiffM,
    TimeTranslation,
    SpaceTranslation,
    SO3,
    Conformal,
    SUSY,
    Other(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum ScaleRegime {
    Classical,
    Quantum,
    Relativistic,
    QuantumField,
    Planck,
    EffectiveField,
    Cosmological,
    CondensedMatter,
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum PhysicsDomain {
    QuantumFieldTheory { subfield: QFTSubfield },
    GeneralRelativity { regime: GRRegime },
    QuantumGravity { approach: QGApproach },
    StatisticalMechanics,
    CondensedMatter,
    QuantumComputing { gate_model: bool },
    MathematicalPhysics { area: MathPhysArea },
    Hybrid(Vec<PhysicsDomain>),
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum QFTSubfield {
    Perturbative,
    NonPerturbative,
    Lattice,
    Topological,
    Conformal,
    Effective,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum GRRegime {
    Weak,
    Strong,
    Cosmological,
    BlackHole,
    Gravitational,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum QGApproach {
    LoopQuantumGravity,
    StringTheory,
    CausalSetTheory,
    AsymptoticSafety,
    Other(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum MathPhysArea {
    DifferentialGeometry,
    AlgebraicTopology,
    RepresentationTheory,
    FunctionalAnalysis,
    CategoryTheory,
    NumberTheory,
    Other(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum ConservationCheck {
    Analytical(String),
    Numerical { epsilon: f64, test_size: usize },
    Assumed,
    Violated(String),
    Unchecked,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct InvariantPreservationConstraint {
    pub hermiticity: ConservationCheck,
    pub unitarity: ConservationCheck,
    pub fermi_anticommutation: ConservationCheck,
    pub conservation_law: ConservationCheck,
    #[serde(default)]
    pub domain_constraints: Vec<DomainConstraint>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct DomainConstraint {
    pub name: String,
    pub check: ConservationCheck,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum CouplingRegime {
    Weak,
    Intermediate,
    Strong,
    Universal,
    Unspecified,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum LatticeSizeRegime {
    Small,
    Medium,
    Large,
    Thermodynamic,
    Unspecified,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum NodalStructure {
    None,
    FixedNode,
    ConstrainedPath,
    ExactNodes,
    Unspecified,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct PhaseContext {
    pub coupling_regime: CouplingRegime,
    pub lattice_size_regime: LatticeSizeRegime,
    pub hamiltonian_family: String,
    pub nodal_assumptions: NodalStructure,
    pub valid_phase_description: Option<String>,
    pub falsifiability_floor: Option<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct BaselineNoveltyAnchor {
    pub baseline_method: String,
    pub baseline_capability: String,
    pub claimed_addition: String,
    pub is_falsifiable: bool,
    pub literature_anchor: Option<String>,
    pub baseline_year: Option<u16>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum SolutionShape {
    SymbolicDerivation,
    NumericSolver {
        signature: String,
    },
    Hybrid {
        symbolic_part: String,
        numeric_part: String,
    },
    ProofStructure,
    TestableFunction {
        input_type: String,
        output_type: String,
        test_cases: Vec<TestCase>,
    },
    Algorithm {
        complexity_class: Option<String>,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct TestCase {
    pub name: String,
    pub input: serde_json::Value,
    pub expected: serde_json::Value,
    pub tolerance: f64,
    pub invariant_checked: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub invariant: Option<PhysicalInvariant>,
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__physics_domain.rs
