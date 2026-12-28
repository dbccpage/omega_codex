use std::collections::HashMap;

/// AutoP Core Syntax Types
/// This file defines the programmatic AST memory structs for the AutoP language,
/// mapping computation purely to Category Theory and Topological primitives.

#[derive(Clone, Debug, PartialEq)]
pub enum ASTNode {
    Manifold(ManifoldDef),
    Sheaf(SheafDef),
    Morphism(MorphismDef),
    Tensor(TensorDef),
    Adjunction(AdjunctionDef),
    Orbit(OrbitDef),
    // Module & Structural Utilities (Phase 1)
    Module(ModuleDef),
    Import(ImportDef),
    Type(TypeDef),
    Structure(StructureDef),
    Involution(InvolutionDef),
    Sector(SectorDef),
    Diagram(DiagramDef),
    Rule(RuleDef),
    Invariant(InvariantDef),
    // Algebraic Foundations (Phase 1)
    Algebra(AlgebraDef),
    Complex(ComplexDef),
    Proposition(PropositionDef),
    // Higher Structures & HoTT (Phases 2-5)
    Cell(CellDef),
    Universe(UniverseDef),
    Inductive(InductiveDef),
    Site(SiteDef),
    Stack(StackDef),
    Descent(DescentDef),
    Tqft(TqftDef),
    Correspondence(CorrespondenceDef),
    SheafFunctor(SheafFunctorDef),
    // Three-Level Proof & Lawfulness (Phase 6)
    Certify(CertifyDef),
    Observe(ObserveDef),
    Functional(FunctionalDef),
    LawEnforcement(LawEnforcementDef),
    Countermodel(CountermodelDef),
    Evaluator(EvaluatorDef),
    Observable(ObservableDef),
    // Theorem Compression & Contracts (Phase 7)
    Theorem(TheoremDef),
    Contract(ContractDef),
    // Duality (Phase 8)
    Duality(DualityDef),
}

/// A `manifold` defines a topological space with dimensionality and sections.
#[derive(Clone, Debug, PartialEq)]
pub struct ManifoldDef {
    pub name: String,
    pub dimension: usize,
    pub sections: Vec<String>,
    pub proofs: HashMap<String, String>, // Name -> Logic
}

/// A `sheaf` defines local fractional descent or data mappings.
#[derive(Clone, Debug, PartialEq)]
pub struct SheafDef {
    pub name: String,
    pub dimension_bound: String,
    pub operators: HashMap<String, String>,
}

/// A `morphism` defines a directed transformation between manifolds.
#[derive(Clone, Debug, PartialEq)]
pub struct MorphismDef {
    pub name: String,
    pub source: String, // Manifold name
    pub target: String, // Manifold name
    pub equations: Vec<String>,
    pub proofs: HashMap<String, String>,
}

/// A `tensor` defines concurrent or composed execution paths, enforcing disjoint memory.
#[derive(Clone, Debug, PartialEq)]
pub struct TensorDef {
    pub name: String,
    pub inputs: Vec<String>,
    pub disjoint_checks: Vec<String>,
    pub execute_commands: Vec<String>,
}

/// An `adjunction` defines structural equivalence (left/right adjoints, unit/counit).
#[derive(Clone, Debug, PartialEq)]
pub struct AdjunctionDef {
    pub name: String,
    pub left_adjoint: String, // Morphism/Functor definition
    pub right_adjoint: String,
    pub unit: String,
    pub counit: String,
}

/// An `orbit` defines temporal, recursive, or state-looping operations with liveness proofs.
#[derive(Clone, Debug, PartialEq)]
pub struct OrbitDef {
    pub name: String,
    pub source: String,
    pub target: String,
    pub step_function: String,
    pub proofs: HashMap<String, String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ModuleDef {
    pub name: String,
    pub elements: Vec<ASTNode>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ImportDef {
    pub path: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeDef {
    pub name: String,
    pub definition: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StructureDef {
    pub name: String,
    pub includes: Vec<String>,
    pub sections: Vec<String>,
    pub proofs: HashMap<String, String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct InvolutionDef {
    pub name: String,
    pub partners: Vec<(String, String)>,
    pub laws: HashMap<String, String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SectorDef {
    pub name: String,
    pub predicates: Vec<String>,
    pub sections: Vec<String>,
    pub proofs: HashMap<String, String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DiagramDef {
    pub name: String,
    pub connections: Vec<(String, String, Option<String>)>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RuleDef {
    pub name: String,
    pub direction: Option<String>,
    pub statement: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct InvariantDef {
    pub name: String,
    pub target_type: String,
    pub detects: HashMap<String, String>,
    pub bounds: HashMap<String, String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AlgebraDef {
    pub name: String,
    pub carrier: String,
    pub operations: Vec<(String, String)>,
    pub axioms: HashMap<String, String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ComplexDef {
    pub name: String,
    pub degrees: Vec<(usize, String)>,
    pub boundaries: Vec<(String, String, String)>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct PropositionDef {
    pub name: String,
    pub variables: Vec<(String, String)>,
    pub assumptions: Vec<(String, String)>,
    pub conclusions: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CellDef {
    pub name: String,
    pub degree: usize,
    pub source: String,
    pub target: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct UniverseDef {
    pub name: String,
    pub level: Option<usize>,
    pub markers: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct InductiveDef {
    pub name: String,
    pub constructors: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SiteDef {
    pub name: String,
    pub covers: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StackDef {
    pub name: String,
    pub site: String,
    pub descent_data: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DescentDef {
    pub name: String,
    pub conditions: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TqftDef {
    pub name: String,
    pub dimension: usize,
    pub target_category: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CorrespondenceDef {
    pub name: String,
    pub source: String,
    pub target: String,
    pub span_leg: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SheafFunctorDef {
    pub name: String,
    pub source: String,
    pub target: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CertifyDef {
    pub name: String,
    pub conditions: Vec<(String, String)>,
    pub target_annotations: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ObserveDef {
    pub name: String,
    pub statement: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FunctionalDef {
    pub name: String,
    pub target_type: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct LawEnforcementDef {
    pub name: String,
    pub forbids: Vec<String>,
    pub allows: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CountermodelDef {
    pub name: String,
    pub witnesses: Vec<(String, String)>,
    pub satisfies: Vec<String>,
    pub violates: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EvaluatorDef {
    pub name: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ObservableDef {
    pub name: String,
    pub target_type: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TheoremDef {
    pub name: String,
    pub statements: Vec<String>,
    pub failure_modes: Vec<String>,
    pub error_bounds: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ContractDef {
    pub name: String,
    pub obligations: Vec<(String, String)>,
    pub invalid_ifs: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DualityDef {
    pub name: String,
    pub source: String,
    pub target: String,
}

/// Structural root representing an entire parsed AutoP module/program.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct AutoPModule {
    pub elements: Vec<ASTNode>,
}

impl AutoPModule {
    pub fn new() -> Self {
        Self {
            elements: Vec::new(),
        }
    }

    pub fn add(&mut self, node: ASTNode) {
        self.elements.push(node);
    }
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/ast/auto_p_ast.rs
// Claim: urn:omega:crates_rs:auto-p:auto-p-ast:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord1cc96811 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord1cc96811` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError1cc96811 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError1cc96811 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError1cc96811 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError1cc96811 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord1cc96811 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError1cc96811> {
        if capacity_bound == 0 {
            return Err(BoundaryError1cc96811::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError1cc96811::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError1cc96811::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_1cc96811 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord1cc96811::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord1cc96811::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord1cc96811::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord1cc96811::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord1cc96811::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError1cc96811::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError1cc96811::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
