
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
