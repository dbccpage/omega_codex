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
