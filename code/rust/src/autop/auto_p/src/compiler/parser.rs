
#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_dbb96583<T> {
    fn checked_invariant_dbb96583(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_dbb96583<T> for Option<T> {
    #[inline]
    fn checked_invariant_dbb96583(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_dbb96583<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_dbb96583(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use logos::Span;
use serde::{Deserialize, Serialize};

use super::lexer::{SpannedToken, Token};

/// A complete `.atp` module — the root of the Topological AST.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AtpModule {
    pub declarations: Vec<Declaration>,
}

/// Top-level declaration kinds. Each maps to a topological construct.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Declaration {
    Manifold(ManifoldDecl),
    Morphism(MorphismDecl),
    Sheaf(SheafDecl),
    Adjunction(AdjunctionDecl),
    Tensor(TensorDecl),
    Orbit(OrbitDecl),
    Functor(FunctorDecl),
    NaturalTransformation(NaturalTransformationDecl),
    Category(CategoryDecl),
    Network(NetworkDecl),
    Deploy(DeployDecl),
    Operad(OperadDecl),
    Bundle(BundleDecl),
    Topos(ToposDecl),
    Presheaf(PresheafDecl),
    Cohomology(CohomologyDecl),
    Operator(OperatorDecl),
    // Module & Structural Utilities (Phase 1)
    Module(ModuleDecl),
    Import(ImportDecl),
    Type(TypeDecl),
    Structure(StructureDecl),
    Involution(InvolutionDecl),
    Sector(SectorDecl),
    Diagram(DiagramDecl),
    Rule(RuleDecl),
    Invariant(InvariantDecl),
    // Algebraic Foundations (Phase 1)
    Algebra(AlgebraDecl),
    Complex(ComplexDecl),
    Proposition(PropositionDecl),
    Proof(ProofDecl),
    // Higher Structures & HoTT (Phases 2-5)
    Cell(CellDecl),
    Universe(UniverseDecl),
    Inductive(InductiveDecl),
    Site(SiteDecl),
    Stack(StackDecl),
    Descent(DescentDecl),
    Tqft(TqftDecl),
    Correspondence(CorrespondenceDecl),
    SheafFunctor(SheafFunctorDecl),
    // Three-Level Proof & Lawfulness (Phase 6)
    Certify(CertifyDecl),
    Observe(ObserveDecl),
    Functional(FunctionalDecl),
    LawEnforcement(LawEnforcementDecl),
    Countermodel(CountermodelDecl),
    Evaluator(EvaluatorDecl),
    Observable(ObservableDecl),
    // Theorem Compression & Contracts (Phase 7)
    Theorem(TheoremDecl),
    Contract(ContractDecl),
    // Duality & Langlands (Phase 8)
    Duality(DualityDecl),
}

impl Declaration {
    pub fn span(&self) -> Span {
        let extractors: [fn(&Self) -> Option<&Span>; 6] = [
            Self::span_group_1,
            Self::span_group_2,
            Self::span_group_3,
            Self::span_group_4,
            Self::span_group_5,
            Self::span_group_6,
        ];
        for extractor in extractors {
            if let Some(s) = extractor(self) {
                return s.clone();
            }
        }
        Self::span_group_7(self)
    }

    fn span_group_1(&self) -> Option<&Span> {
        match self {
            Declaration::Manifold(d) => Some(&d.span),
            Declaration::Morphism(d) => Some(&d.span),
            Declaration::Sheaf(d) => Some(&d.span),
            Declaration::Adjunction(d) => Some(&d.span),
            Declaration::Tensor(d) => Some(&d.span),
            Declaration::Orbit(d) => Some(&d.span),
            Declaration::Functor(d) => Some(&d.span),
            Declaration::NaturalTransformation(d) => Some(&d.span),
            _ => None,
        }
    }

    fn span_group_2(&self) -> Option<&Span> {
        match self {
            Declaration::Category(d) => Some(&d.span),
            Declaration::Network(d) => Some(&d.span),
            Declaration::Deploy(d) => Some(&d.span),
            Declaration::Operad(d) => Some(&d.span),
            Declaration::Bundle(d) => Some(&d.span),
            Declaration::Topos(d) => Some(&d.span),
            Declaration::Presheaf(d) => Some(&d.span),
            Declaration::Cohomology(d) => Some(&d.span),
            _ => None,
        }
    }

    fn span_group_3(&self) -> Option<&Span> {
        match self {
            Declaration::Operator(d) => Some(&d.span),
            Declaration::Module(d) => Some(&d.span),
            Declaration::Import(d) => Some(&d.span),
            Declaration::Type(d) => Some(&d.span),
            Declaration::Structure(d) => Some(&d.span),
            Declaration::Involution(d) => Some(&d.span),
            Declaration::Sector(d) => Some(&d.span),
            Declaration::Diagram(d) => Some(&d.span),
            _ => None,
        }
    }

    fn span_group_4(&self) -> Option<&Span> {
        match self {
            Declaration::Rule(d) => Some(&d.span),
            Declaration::Invariant(d) => Some(&d.span),
            Declaration::Algebra(d) => Some(&d.span),
            Declaration::Complex(d) => Some(&d.span),
            Declaration::Proposition(d) => Some(&d.span),
            Declaration::Proof(d) => Some(&d.span),
            Declaration::Cell(d) => Some(&d.span),
            Declaration::Universe(d) => Some(&d.span),
            _ => None,
        }
    }

    fn span_group_5(&self) -> Option<&Span> {
        match self {
            Declaration::Inductive(d) => Some(&d.span),
            Declaration::Site(d) => Some(&d.span),
            Declaration::Stack(d) => Some(&d.span),
            Declaration::Descent(d) => Some(&d.span),
            Declaration::Tqft(d) => Some(&d.span),
            Declaration::Correspondence(d) => Some(&d.span),
            Declaration::SheafFunctor(d) => Some(&d.span),
            Declaration::Certify(d) => Some(&d.span),
            _ => None,
        }
    }

    fn span_group_6(&self) -> Option<&Span> {
        match self {
            Declaration::Observe(d) => Some(&d.span),
            Declaration::Functional(d) => Some(&d.span),
            Declaration::LawEnforcement(d) => Some(&d.span),
            Declaration::Countermodel(d) => Some(&d.span),
            Declaration::Evaluator(d) => Some(&d.span),
            Declaration::Observable(d) => Some(&d.span),
            Declaration::Theorem(d) => Some(&d.span),
            Declaration::Contract(d) => Some(&d.span),
            _ => None,
        }
    }

    fn span_group_7(&self) -> Span {
        match self {
            Declaration::Duality(d) => d.span.clone(),
            _ => 0..0,
        }
    }
}

/// A manifold declaration: topological space with dimensional bound.
/// `manifold Name : Dim(N) where <sections> <proofs>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ManifoldDecl {
    pub name: String,
    pub dim_bound: usize,
    pub sections: Vec<SectionDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// A morphism declaration: arrow between category objects.
/// `morphism Name : Source -> Target where <equations> <proofs>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MorphismDecl {
    pub name: String,
    pub source: TypeExpr,
    pub target: TypeExpr,
    pub equations: Vec<Equation>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// An operator declaration: transformation on topological states/Hilbert spaces.
/// `operator Name : Source -> Target where <equations> <proofs>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OperatorDecl {
    pub name: String,
    pub source: TypeExpr,
    pub target: TypeExpr,
    pub equations: Vec<Equation>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// A sheaf declaration: module with gluing axiom.
/// `sheaf Name(params) where <sections> <proofs>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SheafDecl {
    pub name: String,
    pub type_params: Vec<String>,
    pub sections: Vec<SectionDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// An adjunction declaration: paired functors F dashv G.
/// `adjunction Name where left F : A -> B  right G : B -> A  unit ...  counit ...`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AdjunctionDecl {
    pub name: String,
    pub left: AdjointArm,
    pub right: AdjointArm,
    pub unit: ProofDecl,
    pub counit: ProofDecl,
    pub span: Span,
}

/// One arm of an adjunction (left or right functor).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AdjointArm {
    pub name: String,
    pub source: TypeExpr,
    pub target: TypeExpr,
}

/// A tensor declaration: parallel composition of disjoint sheaves.
/// `tensor Name(params) where disjoint : ... execute : ...`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TensorDecl {
    pub name: String,
    pub params: Vec<String>,
    pub disjointness_proof: ProofDecl,
    pub execute_expr: Vec<String>,
    pub span: Span,
}

/// An orbit declaration: a blessed cycle (morphism that explicitly closes a loop).
/// `orbit Name : Source -> Target where <equations> <proofs>`
///
/// Orbits tell the boundary checker that a cycle is intentional (e.g. event loops,
/// retry mechanisms, daemons). Without an orbit, a cycle is flagged as an H^1 tear.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OrbitDecl {
    pub name: String,
    pub source: TypeExpr,
    pub target: TypeExpr,
    pub equations: Vec<Equation>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// A section declaration within a manifold or sheaf.
/// `section Name : TypeExpr`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SectionDecl {
    pub name: String,
    pub type_sig: TypeExpr,
    pub span: Span,
}

/// A proof declaration — statement is opaque (Lean 4 verifies externally).
/// `proof Name : <statement tokens>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProofDecl {
    pub name: String,
    pub statement: String,
    pub span: Span,
}

/// A functor declaration: mapping between categories.
/// `functor Name : SourceCat -> TargetCat where <object_maps> <morphism_maps>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FunctorDecl {
    pub name: String,
    pub source_cat: String,
    pub target_cat: String,
    pub object_map: Vec<(String, String)>,
    pub morphism_map: Vec<(String, String)>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// A natural transformation declaration.
/// `natural Name : F => G where <components>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct NaturalTransformationDecl {
    pub name: String,
    pub source_functor: String,
    pub target_functor: String,
    /// Maps generic object names to component morphism applications: `A -> F(A) -> G(A)`
    pub components: Vec<SectionDecl>,
    pub span: Span,
}

/// A category declaration.
/// `category Name where <objects> <morphisms> <proofs>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CategoryDecl {
    pub name: String,
    pub objects: Vec<String>,
    pub morphisms: Vec<MorphismDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// A network declaration: named topology of deployment nodes.
/// `network Name { node N1  node N2 }`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct NetworkDecl {
    pub name: String,
    pub nodes: Vec<String>,
    pub span: Span,
}

/// A deploy directive: bind a morphism to a network node.
/// `deploy MorphismName on NodeName`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DeployDecl {
    pub morphism: String,
    pub target_node: String,
    pub span: Span,
}

/// An operad declaration: n-ary multi-category compositions.
/// `operad Name [: Source -> Target] where <sections> <equations> <proofs>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OperadDecl {
    pub name: String,
    pub source: Option<TypeExpr>,
    pub target: Option<TypeExpr>,
    pub sections: Vec<SectionDecl>,
    pub equations: Vec<Equation>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// A fiber bundle declaration: topological manifold over a base space.
/// `bundle Name : Fiber -> Base where <sections> <proofs>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BundleDecl {
    pub name: String,
    pub fiber: TypeExpr,
    pub base: TypeExpr,
    pub sections: Vec<SectionDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// A topos declaration: Cartesian closed category with subobject classifier.
/// `topos Name where <subobject_classifier> <objects> <morphisms> <proofs>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ToposDecl {
    pub name: String,
    pub subobject_classifier: Option<String>,
    pub objects: Vec<String>,
    pub morphisms: Vec<MorphismDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// A presheaf declaration: structural precursor to sheaf.
/// `presheaf Name(params) where <sections> <proofs>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PresheafDecl {
    pub name: String,
    pub type_params: Vec<String>,
    pub sections: Vec<SectionDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// A cohomology declaration: evaluates invariant algebraic boundaries.
/// `cohomology Name : Source -> Target where <equations> <proofs>`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CohomologyDecl {
    pub name: String,
    pub source: TypeExpr,
    pub target: TypeExpr,
    pub equations: Vec<Equation>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

/// Type expression tree for morphism signatures and section types.
///
/// Discriminated union avoids fragile string matching on operator names.
/// Previously: `TypeExpr { base: String, params: Vec<TypeExpr> }`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TypeExpr {
    /// Simple named type: `A`, `Natural`, `State`
    Named(String),
    /// Arrow type: `A -> B`
    Arrow(Box<TypeExpr>, Box<TypeExpr>),
    /// Product type: `A * B * C`
    Product(Vec<TypeExpr>),
    /// Parameterized type: `Stack(T)`, `Hom(A, B)`
    Parameterized(String, Vec<TypeExpr>),
}

impl TypeExpr {
    /// Returns the base name for simple Named/Parameterized types.
    /// For Arrow/Product, returns the operator string for backward compat.
    pub fn base_name(&self) -> &str {
        match self {
            TypeExpr::Named(s) | TypeExpr::Parameterized(s, _) => s,
            TypeExpr::Arrow(_, _) => "->",
            TypeExpr::Product(_) => "*",
        }
    }

    /// Returns child type expressions as a Vec (backward compat for .params access).
    /// Named → empty, Arrow → [left, right], Product → factors, Parameterized → params.
    pub fn children(&self) -> Vec<&TypeExpr> {
        match self {
            TypeExpr::Named(_) => vec![],
            TypeExpr::Arrow(left, right) => vec![left.as_ref(), right.as_ref()],
            TypeExpr::Product(factors) => factors.iter().collect(),
            TypeExpr::Parameterized(_, params) => params.iter().collect(),
        }
    }
}

impl std::fmt::Display for TypeExpr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            TypeExpr::Named(s) => write!(f, "{}", s),
            TypeExpr::Arrow(left, right) => write!(f, "{} -> {}", left, right),
            TypeExpr::Product(elems) => {
                let parts: Vec<String> = elems.iter().map(|e| e.to_string()).collect();
                write!(f, "{}", parts.join(" * "))
            }
            TypeExpr::Parameterized(name, params) => {
                let parts: Vec<String> = params.iter().map(|e| e.to_string()).collect();
                write!(f, "{}({})", name, parts.join(", "))
            }
        }
    }
}

/// Pattern-matching equation: `lhs = rhs`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Equation {
    pub lhs: Expr,
    pub rhs: Expr,
    pub span: Span,
}

/// Expression tree for equations.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Expr {
    Var(String),
    Int(i64),
    App(String, Vec<Expr>),
    Tuple(Vec<Expr>),
    Compose(Box<Expr>, Box<Expr>),
    BinOp(Box<Expr>, BinOpKind, Box<Expr>),
    /// Unary negation: `-expr`
    Neg(Box<Expr>),
}

/// Binary operator kinds for infix expressions.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum BinOpKind {
    Add, // +
    Sub, // -
    Mul, // *
    Div, // /
    Pow, // ^
}

// ------------------------------------------------------------
// Phase 1: Structural & Algebraic Declaration Structs
// ------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ModuleDecl {
    pub name: String,
    pub declarations: Vec<Declaration>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ImportDecl {
    pub path: Vec<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypeDecl {
    pub name: String,
    pub type_params: Vec<String>,
    pub definition: Option<TypeExpr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StructureDecl {
    pub name: String,
    pub type_params: Vec<String>,
    pub includes: Vec<String>,
    pub sections: Vec<SectionDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InvolutionDecl {
    pub name: String,
    pub partners: Vec<(String, TypeExpr)>,
    pub laws: Vec<(String, String)>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SectorDecl {
    pub name: String,
    pub predicates: Vec<(String, TypeExpr)>,
    pub sections: Vec<SectionDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiagramDecl {
    pub name: String,
    pub nodes: Vec<(String, String)>,
    pub connections: Vec<(String, String)>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RuleDecl {
    pub name: String,
    pub direction: Option<String>,
    pub statement: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InvariantDecl {
    pub name: String,
    pub type_sig: TypeExpr,
    pub detects: Vec<(String, String)>,
    pub bounds: Vec<String>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AlgebraDecl {
    pub name: String,
    pub carrier: TypeExpr,
    pub operations: Vec<(String, TypeExpr)>,
    pub Axioms: Vec<(String, String)>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ComplexDecl {
    pub name: String,
    pub degrees: Vec<(i64, TypeExpr)>,
    pub boundaries: Vec<(String, TypeExpr, TypeExpr)>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PropositionDecl {
    pub name: String,
    pub variables: Vec<(String, TypeExpr)>,
    pub assumptions: Vec<(String, TypeExpr)>,
    pub conclusions: Vec<(String, TypeExpr)>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

// ------------------------------------------------------------
// Phases 2-5: Higher Categories & HoTT
// ------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CellDecl {
    pub name: String,
    pub dim: usize,
    pub source: String,
    pub target: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct UniverseDecl {
    pub name: String,
    pub level: Option<usize>,
    pub closed_under: Vec<String>,
    pub is_univalent: bool,
    pub is_cumulative: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InductiveDecl {
    pub name: String,
    pub params: Vec<String>,
    pub constructors: Vec<(String, TypeExpr)>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SiteDecl {
    pub name: String,
    pub category: String,
    pub covers: Vec<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StackDecl {
    pub name: String,
    pub site: String,
    pub fiber_cat: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DescentDecl {
    pub name: String,
    pub stack: String,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TqftDecl {
    pub name: String,
    pub cobordism_dim: usize,
    pub target_category: String,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CorrespondenceDecl {
    pub name: String,
    pub left: TypeExpr,
    pub right: TypeExpr,
    pub center: Option<TypeExpr>,
    pub equations: Vec<Equation>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SheafFunctorDecl {
    pub name: String,
    pub source: String,
    pub target: String,
    pub object_map: Vec<(String, String)>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

// ------------------------------------------------------------
// Phase 6: Three-Level Proof & Lawfulness
// ------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TargetAnnotation {
    Emits(String),
    Requires(String, String),
    Maps(String, String),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CertifyDecl {
    pub name: String,
    pub params: Vec<String>,
    pub conditions: Vec<(String, String)>,
    pub proofs: Vec<ProofDecl>,
    pub annotations: Vec<TargetAnnotation>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ObserveDecl {
    pub name: String,
    pub params: Vec<String>,
    pub statement: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FunctionalDecl {
    pub name: String,
    pub target_type: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LawEnforcementDecl {
    pub name: String,
    pub forbids: Vec<(String, Option<String>)>,
    pub allows: Vec<String>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CountermodelDecl {
    pub name: String,
    pub witnesses: Vec<(String, Expr)>,
    pub satisfies: Vec<String>,
    pub violates: Vec<String>,
    pub proofs: Vec<ProofDecl>,
    pub annotations: Vec<TargetAnnotation>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EvaluatorDecl {
    pub name: String,
    pub certifiers: Vec<CertifyDecl>,
    pub observations: Vec<ObserveDecl>,
    pub proofs: Vec<ProofDecl>,
    pub annotations: Vec<TargetAnnotation>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ObservableDecl {
    pub name: String,
    pub type_sig: TypeExpr,
    pub span: Span,
}

// ------------------------------------------------------------
// Phase 7: Theorem Compression & Contracts
// ------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TheoremDecl {
    pub name: String,
    pub params: Vec<String>,
    pub statements: Vec<String>,
    pub python_witnesses: Vec<(String, TypeExpr)>,
    pub failure_modes: Vec<String>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ContractDecl {
    pub name: String,
    pub params: Vec<String>,
    pub obligations: Vec<(String, String)>,
    pub invalid_ifs: Vec<String>,
    pub python_witnesses: Vec<(String, TypeExpr)>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

// ------------------------------------------------------------
// Phase 8: Duality
// ------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DualityDecl {
    pub name: String,
    pub left: TypeExpr,
    pub right: TypeExpr,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

// ============================================================
// Parse Error
// ============================================================

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ParseError {
    pub message: String,
    pub span: Option<Span>,
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.span {
            Some(s) => write!(f, "[{}..{}] {}", s.start, s.end, self.message),
            None => write!(f, "{}", self.message),
        }
    }
}

impl std::error::Error for ParseError {}

// ------------------------------------------------------------
// Integer literal range policy
// ------------------------------------------------------------
//
// The lexer yields every digit run as a `u64`. The AST stores `Expr::Int` as
// `i64` and several declaration fields as `usize`. A literal that does not fit
// the target type is a `ParseError` carrying the literal's span; it is never
// wrapped or truncated with `as`. A leading `-` is a separate token, so the
// negated forms also have a checked path: `-9223372036854775808` is the one
// literal whose magnitude exceeds `i64::MAX` while its value fits `i64`.

fn int_range_error(span: Span, n: u64, target: &str) -> ParseError {
    ParseError {
        message: format!("integer literal {n} is out of range for {target}"),
        span: Some(span),
    }
}

/// `n` as a non-negative `i64`, or a range error.
fn int_lit_i64(span: Span, n: u64) -> Result<i64, ParseError> {
    i64::try_from(n).map_err(|_| int_range_error(span, n, "i64"))
}

/// `-n` as an `i64` (accepts `n == 2^63`, giving `i64::MIN`), or a range error.
fn neg_int_lit_i64(span: Span, n: u64) -> Result<i64, ParseError> {
    0i64.checked_sub_unsigned(n)
        .ok_or_else(|| int_range_error(span, n, "a negated i64"))
}

/// `n` as a `usize`, or a range error (lossy on targets narrower than 64 bits).
fn int_lit_usize(span: Span, n: u64) -> Result<usize, ParseError> {
    usize::try_from(n).map_err(|_| int_range_error(span, n, "usize"))
}

// ============================================================
// Token Stream Cursor
// ============================================================

/// Cursor over a slice of SpannedTokens. Tracks position for nom-style parsing.
#[derive(Debug, Clone, Copy)]
struct Cursor<'a> {
    tokens: &'a [SpannedToken],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(tokens: &'a [SpannedToken]) -> Self {
        Self { tokens, pos: 0 }
    }

    fn peek(&self) -> Option<&'a SpannedToken> {
        self.tokens.get(self.pos)
    }

    fn peek_token(&self) -> Option<&Token> {
        self.peek().and_then(|st| st.token.as_ref().ok())
    }

    fn current_span(&self) -> Span {
        self.peek().map(|st| st.span.clone()).unwrap_or(0..0)
    }

    fn advance(&mut self) -> Option<&'a SpannedToken> {
        if self.pos < self.tokens.len() {
            let st = &self.tokens[self.pos];
            self.pos += 1;
            Some(st)
        } else {
            None
        }
    }

    fn at_end(&self) -> bool {
        self.pos >= self.tokens.len()
    }

    /// Expect a specific token, consuming it. Returns error if mismatch.
    fn expect_token(&mut self, expected: &Token) -> Result<Span, ParseError> {
        match self.peek() {
            Some(st) if st.token.as_ref().ok() == Some(expected) => {
                let span = st.span.clone();
                self.pos += 1;
                Ok(span)
            }
            Some(st) => Err(ParseError {
                message: format!("expected {:?}, found {:?}", expected, st.token),
                span: Some(st.span.clone()),
            }),
            None => Err(ParseError {
                message: format!("expected {:?}, found end of input", expected),
                span: None,
            }),
        }
    }

    /// Expect one of several tokens, consuming it. Returns the matched token variant.
    /// Used for accepting Unicode operator aliases alongside ASCII.
    #[allow(dead_code)]
    fn expect_one_of(&mut self, options: &[Token]) -> Result<(Token, Span), ParseError> {
        match self.peek() {
            Some(st) => {
                if let Ok(ref tok) = st.token {
                    for opt in options {
                        if tok == opt {
                            let span = st.span.clone();
                            let matched = tok.clone();
                            self.pos += 1;
                            return Ok((matched, span));
                        }
                    }
                }
                Err(ParseError {
                    message: format!("expected one of {:?}, found {:?}", options, st.token),
                    span: Some(st.span.clone()),
                })
            }
            None => Err(ParseError {
                message: format!("expected one of {:?}, found end of input", options),
                span: None,
            }),
        }
    }

    /// Check if the peeked token matches any of the given options.
    #[allow(dead_code)]
    fn peek_is_one_of(&self, options: &[Token]) -> bool {
        match self.peek_token() {
            Some(tok) => options.contains(tok),
            None => false,
        }
    }

    /// Consume an Ident token and return its string value.
    fn expect_ident(&mut self) -> Result<(String, Span), ParseError> {
        match self.peek() {
            Some(st) => {
                let span = st.span.clone();
                match &st.token {
                    Ok(Token::Ident(name)) => {
                        let name = name.clone();
                        self.pos += 1;
                        Ok((name, span))
                    }
                    Ok(tok) => {
                        let name = token_to_string(tok);
                        if is_name_keyword(tok) {
                            self.pos += 1;
                            Ok((name, span))
                        } else {
                            Err(ParseError {
                                message: format!("expected identifier, found {:?}", tok),
                                span: Some(span),
                            })
                        }
                    }
                    Err(_) => Err(ParseError {
                        message: "expected identifier, found error token".to_string(),
                        span: Some(span),
                    }),
                }
            }
            None => Err(ParseError {
                message: "expected identifier, found end of input".to_string(),
                span: None,
            }),
        }
    }

    /// Consume an Ident or keyword-as-name and return its string value.
    /// Keywords like `empty`, `unit`, `left`, `right` can appear as names
    /// in section/proof/morphism declarations.
    fn expect_name(&mut self) -> Result<(String, Span), ParseError> {
        match self.peek() {
            Some(st) => {
                let span = st.span.clone();
                match &st.token {
                    Ok(Token::Ident(name)) => {
                        let name = name.clone();
                        self.pos += 1;
                        Ok((name, span))
                    }
                    Ok(tok) => {
                        let name = token_to_string(tok);
                        // Accept keywords that can double as names
                        if is_name_keyword(tok) {
                            self.pos += 1;
                            Ok((name, span))
                        } else {
                            Err(ParseError {
                                message: format!("expected name, found {:?}", tok),
                                span: Some(span),
                            })
                        }
                    }
                    Err(_) => Err(ParseError {
                        message: "expected name, found error token".to_string(),
                        span: Some(span),
                    }),
                }
            }
            None => Err(ParseError {
                message: "expected name, found end of input".to_string(),
                span: None,
            }),
        }
    }
}

// No nom needed, pure recursive descent for safety and error propagation.
pub fn parse(tokens: &[SpannedToken]) -> Result<AtpModule, ParseError> {
    let mut input = tokens;
    // Strip trailing EOFs
    while let Some(last) = input.last() {
        if last.token == Ok(Token::EOF) {
            input = &input[..input.len() - 1];
        } else {
            break;
        }
    }

    let mut cursor = Cursor::new(input);
    let mut declarations = Vec::with_capacity(16);

    while !cursor.at_end() {
        let start_pos = cursor.pos;
        let decl = parse_declaration(&mut cursor)?;
        if cursor.pos == start_pos {
            return Err(ParseError {
                message: "Infinite loop detected: parser did not consume input".to_string(),
                span: Some(cursor.current_span()),
            });
        }
        declarations.push(decl);
    }

    Ok(AtpModule { declarations })
}

/// Tokenize and parse source string directly.
pub fn parse_source(source: &str) -> Result<AtpModule, ParseError> {
    let tokens = crate::compiler::lexer::tokenize(source);
    parse(&tokens)
}

// ============================================================
// Declaration Parsers
// ============================================================

fn parse_declaration(c: &mut Cursor) -> Result<Declaration, ParseError> {
    let parsers: [fn(&mut Cursor) -> Option<Result<Declaration, ParseError>>; 7] = [
        parse_decl_group_1,
        parse_decl_group_2,
        parse_decl_group_3,
        parse_decl_group_4,
        parse_decl_group_5,
        parse_decl_group_6,
        parse_decl_group_7,
    ];
    for parser in parsers {
        if let Some(res) = parser(c) {
            return res;
        }
    }
    parse_decl_fallback(c)
}

fn parse_decl_group_1(c: &mut Cursor) -> Option<Result<Declaration, ParseError>> {
    match c.peek_token() {
        Some(Token::Manifold) => Some(parse_manifold(c).map(Declaration::Manifold)),
        Some(Token::Morphism) => Some(parse_morphism(c).map(Declaration::Morphism)),
        Some(Token::Sheaf) => Some(parse_sheaf(c).map(Declaration::Sheaf)),
        Some(Token::Adjunction) => Some(parse_adjunction(c).map(Declaration::Adjunction)),
        Some(Token::Tensor) => Some(parse_tensor(c).map(Declaration::Tensor)),
        Some(Token::Orbit) => Some(parse_orbit(c).map(Declaration::Orbit)),
        Some(Token::Functor) => Some(parse_functor(c).map(Declaration::Functor)),
        _ => None,
    }
}

fn parse_decl_group_2(c: &mut Cursor) -> Option<Result<Declaration, ParseError>> {
    match c.peek_token() {
        Some(Token::Natural) => Some(parse_natural(c).map(Declaration::NaturalTransformation)),
        Some(Token::Category) => Some(parse_category(c).map(Declaration::Category)),
        Some(Token::Network) => Some(parse_network(c).map(Declaration::Network)),
        Some(Token::Deploy) => Some(parse_deploy(c).map(Declaration::Deploy)),
        Some(Token::Operad) => Some(parse_operad(c).map(Declaration::Operad)),
        Some(Token::Bundle) => Some(parse_bundle(c).map(Declaration::Bundle)),
        Some(Token::Topos) => Some(parse_topos(c).map(Declaration::Topos)),
        _ => None,
    }
}

fn parse_decl_group_3(c: &mut Cursor) -> Option<Result<Declaration, ParseError>> {
    match c.peek_token() {
        Some(Token::Presheaf) => Some(parse_presheaf(c).map(Declaration::Presheaf)),
        Some(Token::Cohomology) => Some(parse_cohomology(c).map(Declaration::Cohomology)),
        Some(Token::Operator) | Some(Token::Predicate) => {
            Some(parse_operator(c).map(Declaration::Operator))
        }
        // Module & Structural Utilities (Phase 1)
        Some(Token::Module) => Some(parse_module(c).map(Declaration::Module)),
        Some(Token::Import) => Some(parse_import(c).map(Declaration::Import)),
        Some(Token::TypeKw) => Some(parse_type_decl(c).map(Declaration::Type)),
        Some(Token::Structure) => Some(parse_structure(c).map(Declaration::Structure)),
        _ => None,
    }
}

fn parse_decl_group_4(c: &mut Cursor) -> Option<Result<Declaration, ParseError>> {
    match c.peek_token() {
        Some(Token::Involution) => Some(parse_involution(c).map(Declaration::Involution)),
        Some(Token::Sector) => Some(parse_sector(c).map(Declaration::Sector)),
        Some(Token::Diagram) => Some(parse_diagram(c).map(Declaration::Diagram)),
        Some(Token::Rule) => Some(parse_rule(c).map(Declaration::Rule)),
        Some(Token::Invariant) => Some(parse_invariant(c).map(Declaration::Invariant)),
        // Algebraic Foundations (Phase 1)
        Some(Token::Algebra) => Some(parse_algebra(c).map(Declaration::Algebra)),
        Some(Token::Complex) => Some(parse_complex(c).map(Declaration::Complex)),
        _ => None,
    }
}

fn parse_decl_group_5(c: &mut Cursor) -> Option<Result<Declaration, ParseError>> {
    match c.peek_token() {
        Some(Token::Proposition) => Some(parse_proposition(c).map(Declaration::Proposition)),
        Some(Token::Proof) => Some(parse_proof(c).map(Declaration::Proof)),
        // Higher Structures & HoTT (Phases 2-5)
        Some(Token::Cell) => Some(parse_cell(c).map(Declaration::Cell)),
        Some(Token::Universe) => Some(parse_universe(c).map(Declaration::Universe)),
        Some(Token::Inductive) => Some(parse_inductive(c).map(Declaration::Inductive)),
        Some(Token::Site) => Some(parse_site(c).map(Declaration::Site)),
        Some(Token::Stack) => Some(parse_stack(c).map(Declaration::Stack)),
        _ => None,
    }
}

fn parse_decl_group_6(c: &mut Cursor) -> Option<Result<Declaration, ParseError>> {
    match c.peek_token() {
        Some(Token::Descent) => Some(parse_descent(c).map(Declaration::Descent)),
        Some(Token::Tqft) => Some(parse_tqft(c).map(Declaration::Tqft)),
        Some(Token::Correspondence) => {
            Some(parse_correspondence(c).map(Declaration::Correspondence))
        }
        Some(Token::SheafFunctor) => Some(parse_sheaf_functor(c).map(Declaration::SheafFunctor)),
        // Three-Level Proof & Lawfulness (Phase 6)
        Some(Token::Certify) => Some(parse_certify(c).map(Declaration::Certify)),
        Some(Token::Observe) => Some(parse_observe(c).map(Declaration::Observe)),
        Some(Token::Functional) => Some(parse_functional(c).map(Declaration::Functional)),
        _ => None,
    }
}

fn parse_decl_group_7(c: &mut Cursor) -> Option<Result<Declaration, ParseError>> {
    match c.peek_token() {
        Some(Token::Law) => Some(parse_law_enforcement(c).map(Declaration::LawEnforcement)),
        Some(Token::Countermodel) => Some(parse_countermodel(c).map(Declaration::Countermodel)),
        Some(Token::Evaluator) => Some(parse_evaluator(c).map(Declaration::Evaluator)),
        Some(Token::Observable) => Some(parse_observable(c).map(Declaration::Observable)),
        // Theorem Compression & Contracts (Phase 7)
        Some(Token::Theorem) => Some(parse_theorem(c).map(Declaration::Theorem)),
        Some(Token::Contract) => Some(parse_contract(c).map(Declaration::Contract)),
        // Duality (Phase 8)
        Some(Token::Duality) => Some(parse_duality(c).map(Declaration::Duality)),
        _ => None,
    }
}

fn parse_decl_fallback(c: &mut Cursor) -> Result<Declaration, ParseError> {
    match c.peek_token() {
        // Quarantined (§15) - fail-closed
        Some(Token::Metric) | Some(Token::Repair) => Err(ParseError {
            message: "Quarantined keyword: AutoP forbids optimization metrics and repair Control policies (Section 15 Quarantine invariant, §15)".to_string(),
            span: Some(c.current_span()),
        }),
        Some(tok) => Err(ParseError {
            message: format!("expected declaration, found {:?}", tok),
            span: Some(c.current_span()),
        }),
        None => Err(ParseError {
            message: "unexpected end of input".to_string(),
            span: None,
        }),
    }
}

fn parse_manifold_dim_bound(c: &mut Cursor) -> Result<usize, ParseError> {
    if c.peek_token() != Some(&Token::Dim) {
        return Err(ParseError {
            message: "expected Dim(N) after manifold name".to_string(),
            span: Some(c.current_span()),
        });
    }
    c.advance();
    c.expect_token(&Token::LParen)?;
    match c.peek_token() {
        Some(Token::IntLit(n)) => {
            let val = *n;
            c.advance();
            c.expect_token(&Token::RParen)?;
            Ok(val as usize)
        }
        _ => Err(ParseError {
            message: "expected integer bound inside Dim(...)".to_string(),
            span: Some(c.current_span()),
        }),
    }
}

fn span_end_sections_proofs(
    c: &Cursor,
    sections: &[SectionDecl],
    proofs: &[ProofDecl],
) -> usize {
    proofs
        .last()
        .map(|p| p.span.end)
        .or_else(|| sections.last().map(|s| s.span.end))
        .unwrap_or(c.current_span().start)
}

/// Parse: `manifold Name : Dim(N) where <body>`
fn parse_manifold(c: &mut Cursor) -> Result<ManifoldDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Manifold)?;
    let (name, _) = c.expect_ident()?;
    c.expect_token(&Token::Colon)?;

    let dim_bound = parse_manifold_dim_bound(c)?;

    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }

    let (sections, proofs) = parse_body_sections_proofs(c)?;
    let end = span_end_sections_proofs(c, &sections, &proofs);

    Ok(ManifoldDecl {
        name,
        dim_bound,
        sections,
        proofs,
        span: start..end,
    })
}

/// Parse: `morphism Name : TypeExpr -> TypeExpr where <body>`
///
/// Uses `parse_product_type` (not `parse_type_expr`) for source and target
/// because `->` is structural syntax here, not part of the type expression.
/// Nested arrows like `(A -> B) * C -> D` still work via parenthesized exprs.
fn parse_morphism(c: &mut Cursor) -> Result<MorphismDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Morphism)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;

    let source = parse_product_type(c, 0)?;
    c.expect_token(&Token::Arrow)?;
    let target = parse_product_type(c, 0)?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }

    let (equations, proofs) = parse_body_equations_proofs(c)?;
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .or(equations.last().map(|e| e.span.end))
        .unwrap_or(c.current_span().start);

    Ok(MorphismDecl {
        name,
        source,
        target,
        equations,
        proofs,
        span: start..end,
    })
}

/// Parse: `sheaf Name(Params) where <body>`
fn parse_sheaf(c: &mut Cursor) -> Result<SheafDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Sheaf)?;
    let (name, _) = c.expect_ident()?;

    let type_params = if c.peek_token() == Some(&Token::LParen) {
        parse_param_list(c)?
    } else {
        Vec::new()
    };

    c.expect_token(&Token::Where)?;

    let (sections, proofs) = parse_body_sections_proofs(c)?;
    let end = span_end_sections_proofs(c, &sections, &proofs);

    Ok(SheafDecl {
        name,
        type_params,
        sections,
        proofs,
        span: start..end,
    })
}

fn parse_prefixed_adjoint_arm(c: &mut Cursor, kw: &Token) -> Result<AdjointArm, ParseError> {
    c.expect_token(kw)?;
    parse_adjoint_arm(c)
}

fn parse_keyword_proof_clause(
    c: &mut Cursor,
    kw: &Token,
    label: &str,
) -> Result<ProofDecl, ParseError> {
    c.expect_token(kw)?;
    c.expect_token(&Token::Colon)?;
    parse_proof_statement(c, label)
}

/// Parse: `adjunction Name where left F : A -> B  right G : B -> A  unit : ...  counit : ...`
fn parse_adjunction(c: &mut Cursor) -> Result<AdjunctionDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Adjunction)?;
    let (name, _) = c.expect_ident()?;
    c.expect_token(&Token::Where)?;

    // left arm
    let left = parse_prefixed_adjoint_arm(c, &Token::Left)?;

    // right arm
    let right = parse_prefixed_adjoint_arm(c, &Token::Right)?;

    // unit proof
    let unit = parse_keyword_proof_clause(c, &Token::Unit, "unit")?;

    // counit proof
    let counit = parse_keyword_proof_clause(c, &Token::Counit, "counit")?;

    let end = counit.span.end;

    Ok(AdjunctionDecl {
        name,
        left,
        right,
        unit,
        counit,
        span: start..end,
    })
}

fn parse_execute_names(c: &mut Cursor) -> Result<Vec<String>, ParseError> {
    c.expect_token(&Token::Execute)?;
    c.expect_token(&Token::Colon)?;
    let _exec_start = c.pos;
    let mut exec_names = Vec::new();
    // Collect ident || ident pattern
    loop {
        match c.peek_token() {
            Some(Token::Ident(s)) => {
                exec_names.push(s.clone());
                c.advance();
            }
            Some(Token::Parallel) => {
                c.advance();
            }
            _ => break,
        }
    }
    Ok(exec_names)
}

/// Parse: `tensor Name(params) where disjoint : ... execute : ...`
fn parse_tensor(c: &mut Cursor) -> Result<TensorDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Tensor)?;
    let (name, _) = c.expect_ident()?;

    let params = if c.peek_token() == Some(&Token::LParen) {
        parse_param_list(c)?
    } else {
        Vec::new()
    };

    c.expect_token(&Token::Where)?;

    // disjoint proof
    let disj_proof = parse_keyword_proof_clause(c, &Token::Disjoint, "disjoint")?;

    // execute expr
    let exec_names = parse_execute_names(c)?;
    let end = if exec_names.is_empty() {
        disj_proof.span.end
    } else {
        c.tokens
            .get(c.pos.saturating_sub(1))
            .map(|st| st.span.end)
            .unwrap_or(disj_proof.span.end)
    };

    Ok(TensorDecl {
        name,
        params,
        disjointness_proof: disj_proof,
        execute_expr: exec_names,
        span: start..end,
    })
}

/// Parse: `orbit Name : TypeExpr -> TypeExpr where <body>`
///
/// Syntactically identical to a morphism, but semantically marks the cycle as
/// intentional. The boundary checker uses orbit declarations to distinguish
/// blessed operational cycles from unblessed semantic tears.
fn parse_orbit(c: &mut Cursor) -> Result<OrbitDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Orbit)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;

    let source = parse_product_type(c, 0)?;
    c.expect_token(&Token::Arrow)?;
    let target = parse_product_type(c, 0)?;
    c.expect_token(&Token::Where)?;

    let (equations, proofs) = parse_body_equations_proofs(c)?;
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .or(equations.last().map(|e| e.span.end))
        .unwrap_or(c.current_span().start);

    Ok(OrbitDecl {
        name,
        source,
        target,
        equations,
        proofs,
        span: start..end,
    })
}

fn parse_ident_arrow_pair(c: &mut Cursor) -> Result<(String, String), ParseError> {
    c.advance();
    let (src, _) = c.expect_ident()?;
    c.expect_token(&Token::Arrow)?;
    let (tgt, _) = c.expect_ident()?;
    Ok((src, tgt))
}

fn is_new_morphism_decl_lookahead(c: &Cursor) -> bool {
    // Lookahead: distinguish functor mapping (ident -> ident)
    // from a new top-level declaration (ident : Type -> Type where).
    // If the third token is Colon, this is a new declaration — break.
    c.pos + 2 < c.tokens.len() && matches!(&c.tokens[c.pos + 2].token, Ok(Token::Colon))
}

fn parse_functor_step(
    c: &mut Cursor,
    object_map: &mut Vec<(String, String)>,
    morphism_map: &mut Vec<(String, String)>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Object) => {
            object_map.push(parse_ident_arrow_pair(c)?);
            Ok(true)
        }
        Some(Token::Morphism) if !is_new_morphism_decl_lookahead(c) => {
            morphism_map.push(parse_ident_arrow_pair(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        Some(Token::End) => {
            c.advance();
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// Parse: `functor F : C -> D where ...`
fn parse_functor(c: &mut Cursor) -> Result<FunctorDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Functor)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;

    let (source_cat, _) = c.expect_name()?;
    c.expect_token(&Token::Arrow)?;
    let (target_cat, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }

    let mut object_map = Vec::new();
    let mut morphism_map = Vec::new();
    let mut proofs = Vec::new();

    while parse_functor_step(c, &mut object_map, &mut morphism_map, &mut proofs)? {}

    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);

    Ok(FunctorDecl {
        name,
        source_cat,
        target_cat,
        object_map,
        morphism_map,
        proofs,
        span: start..end,
    })
}

fn parse_natural_components(c: &mut Cursor) -> Result<Vec<SectionDecl>, ParseError> {
    // In AutoP, components are parsed as sections inside natural transformations
    let mut components = Vec::new();
    while c.peek_token() == Some(&Token::Component) {
        c.advance();
        let (comp_name, _) = c.expect_ident()?;
        c.expect_token(&Token::Colon)?;
        let type_sig = parse_type_expr(c, 0)?;
        let span = c.current_span();
        components.push(SectionDecl {
            name: comp_name,
            type_sig,
            span,
        });
    }
    Ok(components)
}

/// Parse: `natural eta : F => G where ...`
fn parse_natural(c: &mut Cursor) -> Result<NaturalTransformationDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Natural)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;

    let (source_functor, _) = c.expect_name()?;
    c.expect_token(&Token::DoubleArrow)?;
    let (target_functor, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }

    let components = parse_natural_components(c)?;

    let end = components
        .last()
        .map(|c| c.span.end)
        .unwrap_or(c.current_span().start);

    Ok(NaturalTransformationDecl {
        name,
        source_functor,
        target_functor,
        components,
        span: start..end,
    })
}

fn parse_category_object_entry(c: &mut Cursor) -> Result<String, ParseError> {
    c.advance();
    let (mut obj, _) = c.expect_ident()?;
    if c.peek_token() == Some(&Token::LParen) {
        let params = parse_param_list(c)?;
        obj = format!("{}({})", obj, params.join(", "));
    }
    Ok(obj)
}

fn is_category_terminator(tok: Option<&Token>, brace_style: bool) -> bool {
    matches!(tok, Some(Token::End)) || (brace_style && matches!(tok, Some(Token::RBrace)))
}

fn parse_category_step(
    c: &mut Cursor,
    brace_style: bool,
    objects: &mut Vec<String>,
    morphisms: &mut Vec<MorphismDecl>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    if is_category_terminator(c.peek_token(), brace_style) {
        c.advance(); // consume 'end' or '}'
        return Ok(false);
    }
    match c.peek_token() {
        Some(Token::Object) => {
            objects.push(parse_category_object_entry(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        Some(Token::Morphism) if brace_style => {
            // Embedded morphism: only in brace-delimited blocks.
            morphisms.push(parse_morphism(c)?);
            Ok(true)
        }
        _ => Ok(false), // backward compat: no 'end' for simple where-categories
    }
}

/// Parse: `category C where ...` or `category C { ... }`
///
/// The brace-delimited form enables embedded morphisms.
/// The `where`-form only accepts `object` and `proof` (backward compat).
/// Both forms accept `end` as a terminator.
fn parse_category(c: &mut Cursor) -> Result<CategoryDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Category)?;
    let (name, _) = c.expect_name()?;

    // Determine block style: brace-delimited or where-delimited
    let brace_style = c.peek_token() == Some(&Token::LBrace);
    if brace_style || c.peek_token() == Some(&Token::Where) {
        c.advance(); // consume '{' or 'where'
    }

    let mut objects = Vec::new();
    let mut morphisms = Vec::new();
    let mut proofs = Vec::new();

    while parse_category_step(c, brace_style, &mut objects, &mut morphisms, &mut proofs)? {}

    let end = proofs
        .last()
        .map(|p| p.span.end)
        .or(morphisms.last().map(|m| m.span.end))
        .unwrap_or(c.current_span().start);

    Ok(CategoryDecl {
        name,
        objects,
        morphisms,
        proofs,
        span: start..end,
    })
}

/// Parse: `network Name { node N1  node N2 ... }`
fn parse_network(c: &mut Cursor) -> Result<NetworkDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Network)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::LBrace)?;

    let mut nodes = Vec::new();
    loop {
        match c.peek_token() {
            Some(Token::Node) => {
                c.advance();
                let (node_name, _) = c.expect_ident()?;
                nodes.push(node_name);
            }
            Some(Token::RBrace) => {
                c.advance();
                break;
            }
            Some(tok) => {
                return Err(ParseError {
                    message: format!("expected 'node' or '}}' in network block, found {:?}", tok),
                    span: Some(c.current_span()),
                });
            }
            None => {
                return Err(ParseError {
                    message: "unexpected end of input in network block".to_string(),
                    span: None,
                });
            }
        }
    }

    let end = c.current_span().start;
    Ok(NetworkDecl {
        name,
        nodes,
        span: start..end,
    })
}

/// Parse: `deploy MorphismName on NodeName`
fn parse_deploy(c: &mut Cursor) -> Result<DeployDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Deploy)?;
    let (morphism, _) = c.expect_name()?;
    c.expect_token(&Token::On)?;
    let (target_node, _) = c.expect_name()?;
    let end = c.current_span().start;

    Ok(DeployDecl {
        morphism,
        target_node,
        span: start..end,
    })
}

fn parse_operad_header_sig(
    c: &mut Cursor,
) -> Result<(Option<TypeExpr>, Option<TypeExpr>), ParseError> {
    if c.peek_token() != Some(&Token::Colon) {
        return Ok((None, None));
    }
    c.advance();
    let source = Some(parse_type_expr(c, 0)?);
    let target = if c.peek_token() == Some(&Token::Arrow) {
        c.advance();
        Some(parse_type_expr(c, 0)?)
    } else {
        None
    };
    Ok((source, target))
}

fn parse_operad_step(
    c: &mut Cursor,
    sections: &mut Vec<SectionDecl>,
    equations: &mut Vec<Equation>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Section) => {
            sections.push(parse_section(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        Some(Token::End) => {
            c.advance();
            Ok(false)
        }
        Some(Token::Ident(_)) | Some(Token::LParen) | Some(Token::IntLit(_)) => {
            equations.push(parse_equation(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// Parse: `operad Name [: Source -> Target] where <sections> <equations> <proofs>`
fn parse_operad(c: &mut Cursor) -> Result<OperadDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Operad)?;
    let (name, _) = c.expect_name()?;

    let (source, target) = parse_operad_header_sig(c)?;

    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }

    let mut sections = Vec::new();
    let mut equations = Vec::new();
    let mut proofs = Vec::new();

    while parse_operad_step(c, &mut sections, &mut equations, &mut proofs)? {}

    let end = proofs
        .last()
        .map(|p| p.span.end)
        .or(equations.last().map(|e| e.span.end))
        .or(sections.last().map(|s| s.span.end))
        .unwrap_or(c.current_span().start);

    Ok(OperadDecl {
        name,
        source,
        target,
        sections,
        equations,
        proofs,
        span: start..end,
    })
}

/// Parse: `bundle Name : Fiber -> Base where <sections> <proofs>`
fn parse_bundle(c: &mut Cursor) -> Result<BundleDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Bundle)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;

    let fiber = parse_product_type(c, 0)?;
    c.expect_token(&Token::Arrow)?;
    let base = parse_product_type(c, 0)?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }

    let (sections, proofs) = parse_body_sections_proofs(c)?;
    let end = span_end_sections_proofs(c, &sections, &proofs);

    Ok(BundleDecl {
        name,
        fiber,
        base,
        sections,
        proofs,
        span: start..end,
    })
}

fn is_ident_named(tok: Option<&Token>, expected: &str) -> bool {
    matches!(tok, Some(Token::Ident(s)) if s == expected)
}

fn parse_topos_step(
    c: &mut Cursor,
    subobject_classifier: &mut Option<String>,
    objects: &mut Vec<String>,
    morphisms: &mut Vec<MorphismDecl>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    if is_ident_named(c.peek_token(), "subobject_classifier") {
        c.advance();
        let (classifier, _) = c.expect_ident()?;
        *subobject_classifier = Some(classifier);
        return Ok(true);
    }
    match c.peek_token() {
        Some(Token::Object) => {
            c.advance();
            let (obj, _) = c.expect_ident()?;
            objects.push(obj);
            Ok(true)
        }
        Some(Token::Morphism) => {
            morphisms.push(parse_morphism(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        Some(Token::End) => {
            c.advance();
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// Parse: `topos Name where <subobject_classifier> <objects> <morphisms> <proofs>`
fn parse_topos(c: &mut Cursor) -> Result<ToposDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Topos)?;
    let (name, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }

    let mut subobject_classifier = None;
    let mut objects = Vec::new();
    let mut morphisms = Vec::new();
    let mut proofs = Vec::new();

    while parse_topos_step(
        c,
        &mut subobject_classifier,
        &mut objects,
        &mut morphisms,
        &mut proofs,
    )? {}

    let end = proofs
        .last()
        .map(|p| p.span.end)
        .or(morphisms.last().map(|m| m.span.end))
        .unwrap_or(c.current_span().start);

    Ok(ToposDecl {
        name,
        subobject_classifier,
        objects,
        morphisms,
        proofs,
        span: start..end,
    })
}

/// Parse: `presheaf Name(params) where <sections> <proofs>`
fn parse_presheaf(c: &mut Cursor) -> Result<PresheafDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Presheaf)?;
    let (name, _) = c.expect_name()?;

    let type_params = if c.peek_token() == Some(&Token::LParen) {
        parse_param_list(c)?
    } else {
        Vec::new()
    };

    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }

    let (sections, proofs) = parse_body_sections_proofs(c)?;
    let end = span_end_sections_proofs(c, &sections, &proofs);

    Ok(PresheafDecl {
        name,
        type_params,
        sections,
        proofs,
        span: start..end,
    })
}

/// Parse: `cohomology Name : Source -> Target where <equations> <proofs>`
fn parse_cohomology(c: &mut Cursor) -> Result<CohomologyDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Cohomology)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;

    let source = parse_product_type(c, 0)?;
    c.expect_token(&Token::Arrow)?;
    let target = parse_product_type(c, 0)?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }

    let (equations, proofs) = parse_body_equations_proofs(c)?;
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .or(equations.last().map(|e| e.span.end))
        .unwrap_or(c.current_span().start);

    Ok(CohomologyDecl {
        name,
        source,
        target,
        equations,
        proofs,
        span: start..end,
    })
}

fn expect_operator_or_predicate(c: &mut Cursor) -> Result<Span, ParseError> {
    if c.peek_token() == Some(&Token::Predicate) {
        c.expect_token(&Token::Predicate)
    } else {
        c.expect_token(&Token::Operator)
    }
}

/// Parse: `operator Name : Source -> Target where <equations> <proofs>`
fn parse_operator(c: &mut Cursor) -> Result<OperatorDecl, ParseError> {
    let start = c.current_span().start;
    expect_operator_or_predicate(c)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;

    let source = parse_product_type(c, 0)?;
    c.expect_token(&Token::Arrow)?;
    let target = parse_product_type(c, 0)?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }

    let (equations, proofs) = parse_body_equations_proofs(c)?;
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .or(equations.last().map(|e| e.span.end))
        .unwrap_or(c.current_span().start);

    Ok(OperatorDecl {
        name,
        source,
        target,
        equations,
        proofs,
        span: start..end,
    })
}

// ------------------------------------------------------------
// Phase 1: Structural & Algebraic Parsers
// ------------------------------------------------------------

fn parse_module_delimiter(c: &mut Cursor) -> (bool, bool) {
    if c.peek_token() == Some(&Token::LBrace) {
        c.advance();
        (true, true)
    } else if c.peek_token() == Some(&Token::Where) {
        c.advance();
        (true, false)
    } else {
        if c.peek_token() == Some(&Token::Semi) {
            c.advance();
        }
        (false, false)
    }
}

fn is_module_body_end(c: &Cursor, use_brace: bool) -> bool {
    let stop_tok = if use_brace {
        &Token::RBrace
    } else {
        &Token::End
    };
    c.peek_token() == Some(stop_tok)
}

fn parse_module_declarations(
    c: &mut Cursor,
    use_brace: bool,
) -> Result<Vec<Declaration>, ParseError> {
    let mut declarations = Vec::new();
    while !c.at_end() {
        if is_module_body_end(c, use_brace) {
            c.advance();
            break;
        }
        declarations.push(parse_declaration(c)?);
    }
    Ok(declarations)
}

fn parse_module(c: &mut Cursor) -> Result<ModuleDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Module)?;
    let (name, _) = c.expect_name()?;
    let (has_body, use_brace) = parse_module_delimiter(c);
    let declarations = if has_body {
        parse_module_declarations(c, use_brace)?
    } else {
        Vec::new()
    };
    let end = declarations
        .last()
        .map(|d| d.span().end)
        .unwrap_or(c.current_span().start);
    Ok(ModuleDecl {
        name,
        declarations,
        span: start..end,
    })
}

fn parse_import(c: &mut Cursor) -> Result<ImportDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Import)?;
    let mut path = Vec::new();
    let (first, _) = c.expect_name()?;
    path.push(first);
    while c.peek_token() == Some(&Token::DoubleColon) || c.peek_token() == Some(&Token::Dot) {
        c.advance();
        let (seg, _) = c.expect_name()?;
        path.push(seg);
    }
    if c.peek_token() == Some(&Token::Semi) {
        c.advance();
    }
    let end = c.current_span().start;
    Ok(ImportDecl {
        path,
        span: start..end,
    })
}

fn parse_brackets_or_params(c: &mut Cursor) -> Result<Vec<String>, ParseError> {
    if c.peek_token() == Some(&Token::LBracket) {
        c.advance();
        let mut params = Vec::new();
        while let Some(Token::Ident(_)) = c.peek_token() {
            let (param, _) = c.expect_name()?;
            params.push(param);
            if c.peek_token() == Some(&Token::Comma) {
                c.advance();
            }
        }
        c.expect_token(&Token::RBracket)?;
        Ok(params)
    } else if c.peek_token() == Some(&Token::LParen) {
        parse_param_list(c)
    } else {
        Ok(Vec::new())
    }
}

fn parse_type_decl(c: &mut Cursor) -> Result<TypeDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::TypeKw)?;
    let (name, _) = c.expect_name()?;
    let type_params = parse_brackets_or_params(c)?;
    let definition = if c.peek_token() == Some(&Token::Equals) {
        c.advance();
        Some(parse_type_expr(c, 0)?)
    } else {
        None
    };
    if c.peek_token() == Some(&Token::Semi) {
        c.advance();
    }
    let end = c.current_span().start;
    Ok(TypeDecl {
        name,
        type_params,
        definition,
        span: start..end,
    })
}

fn parse_structure_step(
    c: &mut Cursor,
    includes: &mut Vec<String>,
    sections: &mut Vec<SectionDecl>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Include) => {
            c.advance();
            let (inc, _) = c.expect_name()?;
            includes.push(inc);
            Ok(true)
        }
        Some(Token::Section) => {
            sections.push(parse_section(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_structure(c: &mut Cursor) -> Result<StructureDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Structure)?;
    let (name, _) = c.expect_name()?;
    let type_params = parse_brackets_or_params(c)?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut includes = Vec::new();
    let mut sections = Vec::new();
    let mut proofs = Vec::new();
    while parse_structure_step(c, &mut includes, &mut sections, &mut proofs)? {}
    let end = span_end_sections_proofs(c, &sections, &proofs);
    Ok(StructureDecl {
        name,
        type_params,
        includes,
        sections,
        proofs,
        span: start..end,
    })
}

fn parse_involution_partner(c: &mut Cursor) -> Result<(String, TypeExpr), ParseError> {
    c.advance();
    let pname = if c.peek_token() == Some(&Token::Colon) {
        "partner".to_string()
    } else {
        let (name, _) = c.expect_name()?;
        name
    };
    c.expect_token(&Token::Colon)?;
    let ty = parse_type_expr(c, 0)?;
    Ok((pname, ty))
}

fn parse_named_stmt_clause(c: &mut Cursor) -> Result<(String, ProofDecl), ParseError> {
    c.advance();
    let (cname, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let stmt = parse_proof_statement(c, &cname)?;
    Ok((cname, stmt))
}

fn parse_involution_step(
    c: &mut Cursor,
    partners: &mut Vec<(String, TypeExpr)>,
    laws: &mut Vec<(String, String)>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Partner) => {
            partners.push(parse_involution_partner(c)?);
            Ok(true)
        }
        Some(Token::Law) => {
            let (lname, stmt) = parse_named_stmt_clause(c)?;
            laws.push((lname, stmt.statement));
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_involution(c: &mut Cursor) -> Result<InvolutionDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Involution)?;
    let (name, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut partners = Vec::new();
    let mut laws = Vec::new();
    let mut proofs = Vec::new();
    while parse_involution_step(c, &mut partners, &mut laws, &mut proofs)? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(InvolutionDecl {
        name,
        partners,
        laws,
        proofs,
        span: start..end,
    })
}

fn parse_sector_predicate_clause(
    c: &mut Cursor,
    predicates: &mut Vec<(String, TypeExpr)>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<(), ParseError> {
    c.advance();
    if c.peek_token() == Some(&Token::Colon) {
        c.advance();
        let ty = parse_type_expr(c, 0)?;
        predicates.push(("predicate".to_string(), ty));
        return Ok(());
    }
    let (pname, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Colon) {
        c.advance();
        let ty = parse_type_expr(c, 0)?;
        predicates.push((pname, ty));
    } else {
        let stmt = parse_proof_statement(c, &pname)?;
        proofs.push(ProofDecl {
            name: pname,
            statement: stmt.statement,
            span: stmt.span,
        });
    }
    Ok(())
}

fn parse_sector_step(
    c: &mut Cursor,
    predicates: &mut Vec<(String, TypeExpr)>,
    sections: &mut Vec<SectionDecl>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Predicate) => {
            parse_sector_predicate_clause(c, predicates, proofs)?;
            Ok(true)
        }
        Some(Token::Section) => {
            sections.push(parse_section(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_sector(c: &mut Cursor) -> Result<SectorDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Sector)?;
    let (name, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut predicates = Vec::new();
    let mut sections = Vec::new();
    let mut proofs = Vec::new();
    while parse_sector_step(c, &mut predicates, &mut sections, &mut proofs)? {}
    let end = span_end_sections_proofs(c, &sections, &proofs);
    Ok(SectorDecl {
        name,
        predicates,
        sections,
        proofs,
        span: start..end,
    })
}

fn parse_diagram_port(c: &mut Cursor) -> Result<String, ParseError> {
    let (mut port, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Dot) {
        c.advance();
        let (sub, _) = c.expect_name()?;
        port.push('.');
        port.push_str(&sub);
    }
    Ok(port)
}

fn parse_diagram_step(
    c: &mut Cursor,
    nodes: &mut Vec<(String, String)>,
    connections: &mut Vec<(String, String)>,
) -> Result<(), ParseError> {
    match c.peek_token() {
        Some(Token::Node) => {
            c.advance();
            let (nname, _) = c.expect_name()?;
            c.expect_token(&Token::Colon)?;
            let (ntype, _) = c.expect_name()?;
            nodes.push((nname, ntype));
        }
        Some(Token::Connect) => {
            c.advance();
            let from_port = parse_diagram_port(c)?;
            c.expect_token(&Token::Arrow)?;
            let to_port = parse_diagram_port(c)?;
            connections.push((from_port, to_port));
        }
        _ => {
            c.advance();
        }
    }
    Ok(())
}

fn parse_diagram(c: &mut Cursor) -> Result<DiagramDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Diagram)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::LBrace)?;
    let mut nodes = Vec::new();
    let mut connections = Vec::new();
    while c.peek_token() != Some(&Token::RBrace) && !c.at_end() {
        parse_diagram_step(c, &mut nodes, &mut connections)?;
    }
    let end_span = c.expect_token(&Token::RBrace)?;
    Ok(DiagramDecl {
        name,
        nodes,
        connections,
        span: start..end_span.end,
    })
}

fn parse_rule(c: &mut Cursor) -> Result<RuleDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Rule)?;
    let (name, _) = c.expect_name()?;
    let direction = if c.peek_token() == Some(&Token::LBracket) {
        c.advance();
        let (dir, _) = c.expect_name()?;
        c.expect_token(&Token::RBracket)?;
        Some(dir)
    } else {
        None
    };
    c.expect_token(&Token::Colon)?;
    let stmt = parse_proof_statement(c, &name)?;
    Ok(RuleDecl {
        name,
        direction,
        statement: stmt.statement,
        span: start..stmt.span.end,
    })
}

fn parse_invariant_step(
    c: &mut Cursor,
    detects: &mut Vec<(String, String)>,
    bounds: &mut Vec<String>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Detect) => {
            let (dname, stmt) = parse_named_stmt_clause(c)?;
            detects.push((dname, stmt.statement));
            Ok(true)
        }
        Some(Token::Bound) => {
            let (bname, stmt) = parse_named_stmt_clause(c)?;
            bounds.push(format!("{}: {}", bname, stmt.statement));
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_invariant(c: &mut Cursor) -> Result<InvariantDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Invariant)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let type_sig = parse_type_expr(c, 0)?;
    let mut detects = Vec::new();
    let mut bounds = Vec::new();
    let mut proofs = Vec::new();
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
        while parse_invariant_step(c, &mut detects, &mut bounds, &mut proofs)? {}
    }
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(InvariantDecl {
        name,
        type_sig,
        detects,
        bounds,
        proofs,
        span: start..end,
    })
}

fn parse_named_type_clause(c: &mut Cursor) -> Result<(String, TypeExpr), ParseError> {
    c.advance();
    let (cname, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let ty = parse_type_expr(c, 0)?;
    Ok((cname, ty))
}

fn parse_algebra_step(
    c: &mut Cursor,
    carrier: &mut TypeExpr,
    operations: &mut Vec<(String, TypeExpr)>,
    Axioms: &mut Vec<(String, String)>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    if is_ident_named(c.peek_token(), "carrier") {
        c.advance();
        c.expect_token(&Token::Colon)?;
        *carrier = parse_type_expr(c, 0)?;
        return Ok(true);
    }
    match c.peek_token() {
        Some(Token::Operation) => {
            operations.push(parse_named_type_clause(c)?);
            Ok(true)
        }
        Some(Token::Axiom) => {
            let (aname, stmt) = parse_named_stmt_clause(c)?;
            axioms.push((aname, stmt.statement));
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_algebra(c: &mut Cursor) -> Result<AlgebraDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Algebra)?;
    let (name, _) = c.expect_name()?;
    let mut carrier = if c.peek_token() == Some(&Token::Colon) {
        c.advance();
        parse_type_expr(c, 0)?
    } else {
        TypeExpr::Named("Self".to_string())
    };
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut operations = Vec::new();
    let mut Axioms = Vec::new();
    let mut proofs = Vec::new();
    while parse_algebra_step(c, &mut carrier, &mut operations, &mut Axioms, &mut proofs)? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(AlgebraDecl {
        name,
        carrier,
        operations,
        Axioms,
        proofs,
        span: start..end,
    })
}

fn parse_complex_degree_int(c: &mut Cursor) -> Result<i64, ParseError> {
    if c.peek_token() == Some(&Token::Minus) {
        c.advance();
        match c.peek_token() {
            Some(Token::IntLit(n)) => {
                let val = neg_int_lit_i64(c.current_span(), *n)?;
                c.advance();
                Ok(val)
            }
            _ => Ok(0i64),
        }
    } else {
        match c.peek_token() {
            Some(Token::IntLit(n)) => {
                let val = int_lit_i64(c.current_span(), *n)?;
                c.advance();
                Ok(val)
            }
            _ => Ok(0i64),
        }
    }
}

fn parse_complex_boundary_clause(
    c: &mut Cursor,
) -> Result<(String, TypeExpr, TypeExpr), ParseError> {
    c.advance();
    let (bname, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let src = parse_product_type(c, 0)?;
    c.expect_token(&Token::Arrow)?;
    let tgt = parse_product_type(c, 0)?;
    Ok((bname, src, tgt))
}

fn parse_complex_step(
    c: &mut Cursor,
    degrees: &mut Vec<(i64, TypeExpr)>,
    boundaries: &mut Vec<(String, TypeExpr, TypeExpr)>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Degree) => {
            c.advance();
            let deg = parse_complex_degree_int(c)?;
            c.expect_token(&Token::Colon)?;
            let ty = parse_type_expr(c, 0)?;
            degrees.push((deg, ty));
            Ok(true)
        }
        Some(Token::Boundary) => {
            boundaries.push(parse_complex_boundary_clause(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_complex(c: &mut Cursor) -> Result<ComplexDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Complex)?;
    let (name, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut degrees = Vec::new();
    let mut boundaries = Vec::new();
    let mut proofs = Vec::new();
    while parse_complex_step(c, &mut degrees, &mut boundaries, &mut proofs)? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(ComplexDecl {
        name,
        degrees,
        boundaries,
        proofs,
        span: start..end,
    })
}

fn parse_proposition_step(
    c: &mut Cursor,
    variables: &mut Vec<(String, TypeExpr)>,
    assumptions: &mut Vec<(String, TypeExpr)>,
    conclusions: &mut Vec<(String, TypeExpr)>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Variable) => {
            variables.push(parse_named_type_clause(c)?);
            Ok(true)
        }
        Some(Token::Assume) => {
            assumptions.push(parse_named_type_clause(c)?);
            Ok(true)
        }
        Some(Token::Conclude) => {
            conclusions.push(parse_named_type_clause(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_proposition(c: &mut Cursor) -> Result<PropositionDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Proposition)?;
    let (name, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut variables = Vec::new();
    let mut assumptions = Vec::new();
    let mut conclusions = Vec::new();
    let mut proofs = Vec::new();
    while parse_proposition_step(
        c,
        &mut variables,
        &mut assumptions,
        &mut conclusions,
        &mut proofs,
    )? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(PropositionDecl {
        name,
        variables,
        assumptions,
        conclusions,
        proofs,
        span: start..end,
    })
}

// ------------------------------------------------------------
// Phases 2-5: Higher Categories & HoTT Parsers
// ------------------------------------------------------------

fn parse_optional_paren_usize(c: &mut Cursor) -> Result<Option<usize>, ParseError> {
    if c.peek_token() != Some(&Token::LParen) {
        return Ok(None);
    }
    c.advance();
    let val = match c.peek_token() {
        Some(Token::IntLit(n)) => {
            let v = int_lit_usize(c.current_span(), *n)?;
            c.advance();
            Some(v)
        }
        _ => None,
    };
    c.expect_token(&Token::RParen)?;
    Ok(val)
}

fn parse_cell(c: &mut Cursor) -> Result<CellDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Cell)?;
    let (name, _) = c.expect_name()?;
    let dim = parse_optional_paren_usize(c)?.unwrap_or(1);
    c.expect_token(&Token::Colon)?;
    let (source, _) = c.expect_name()?;
    if matches!(c.peek_token(), Some(Token::DoubleArrow) | Some(Token::Arrow)) {
        c.advance();
    }
    let (target, _) = c.expect_name()?;
    let end = c.current_span().start;
    Ok(CellDecl {
        name,
        dim,
        source,
        target,
        span: start..end,
    })
}

fn parse_closed_under_idents(c: &mut Cursor, closed_under: &mut Vec<String>) {
    c.advance();
    while let Some(Token::Ident(cname)) = c.peek_token() {
        closed_under.push(cname.clone());
        c.advance();
        if c.peek_token() == Some(&Token::Comma) {
            c.advance();
        } else {
            break;
        }
    }
}

fn parse_universe_where_body(
    c: &mut Cursor,
    closed_under: &mut Vec<String>,
    is_univalent: &mut bool,
    is_cumulative: &mut bool,
) {
    while !c.at_end() {
        match c.peek_token() {
            Some(Token::Ident(s)) if s == "closed_under" => {
                parse_closed_under_idents(c, closed_under);
            }
            Some(Token::Ident(s)) if s == "univalent" => {
                *is_univalent = true;
                c.advance();
            }
            Some(Token::Ident(s)) if s == "cumulative" => {
                *is_cumulative = true;
                c.advance();
            }
            _ => break,
        }
    }
}

fn parse_universe(c: &mut Cursor) -> Result<UniverseDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Universe)?;
    let level = parse_optional_paren_usize(c)?;
    let (name, _) = c.expect_name()?;
    let mut closed_under = Vec::new();
    let mut is_univalent = false;
    let mut is_cumulative = false;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
        parse_universe_where_body(
            c,
            &mut closed_under,
            &mut is_univalent,
            &mut is_cumulative,
        );
    }
    let end = c.current_span().start;
    Ok(UniverseDecl {
        name,
        level,
        closed_under,
        is_univalent,
        is_cumulative,
        span: start..end,
    })
}

fn parse_inductive(c: &mut Cursor) -> Result<InductiveDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Inductive)?;
    let (name, _) = c.expect_name()?;
    let params = if c.peek_token() == Some(&Token::LParen) {
        parse_param_list(c)?
    } else {
        Vec::new()
    };
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut constructors = Vec::new();
    while c.peek_token() == Some(&Token::Constructor) {
        constructors.push(parse_named_type_clause(c)?);
    }
    let end = c.current_span().start;
    Ok(InductiveDecl {
        name,
        params,
        constructors,
        span: start..end,
    })
}

fn parse_site(c: &mut Cursor) -> Result<SiteDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Site)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let (category, _) = c.expect_name()?;
    let mut covers = Vec::new();
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
        while c.peek_token() == Some(&Token::Cover) {
            c.advance();
            let (cov, _) = c.expect_name()?;
            covers.push(cov);
        }
    }
    let end = c.current_span().start;
    Ok(SiteDecl {
        name,
        category,
        covers,
        span: start..end,
    })
}

fn parse_stack(c: &mut Cursor) -> Result<StackDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Stack)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let (site, _) = c.expect_name()?;
    c.expect_token(&Token::Arrow)?;
    let (fiber_cat, _) = c.expect_name()?;
    let end = c.current_span().start;
    Ok(StackDecl {
        name,
        site,
        fiber_cat,
        span: start..end,
    })
}

fn parse_where_proof_list(c: &mut Cursor) -> Result<Vec<ProofDecl>, ParseError> {
    let mut proofs = Vec::new();
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
        while c.peek_token() == Some(&Token::Proof) {
            proofs.push(parse_proof(c)?);
        }
    }
    Ok(proofs)
}

fn parse_descent(c: &mut Cursor) -> Result<DescentDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Descent)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let (stack, _) = c.expect_name()?;
    let proofs = parse_where_proof_list(c)?;
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(DescentDecl {
        name,
        stack,
        proofs,
        span: start..end,
    })
}

fn parse_tqft(c: &mut Cursor) -> Result<TqftDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Tqft)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::From)?;
    let _ = c.expect_name()?;
    let cobordism_dim = parse_optional_paren_usize(c)?.unwrap_or(2);
    c.expect_token(&Token::To)?;
    let (target_category, _) = c.expect_name()?;
    let proofs = parse_where_proof_list(c)?;
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(TqftDecl {
        name,
        cobordism_dim,
        target_category,
        proofs,
        span: start..end,
    })
}

fn parse_correspondence_rhs(
    c: &mut Cursor,
) -> Result<(Option<TypeExpr>, TypeExpr), ParseError> {
    if c.peek_token() == Some(&Token::BackArrow) {
        c.advance();
        let mid = parse_product_type(c, 0)?;
        c.expect_token(&Token::Arrow)?;
        let r = parse_product_type(c, 0)?;
        Ok((Some(mid), r))
    } else {
        if matches!(c.peek_token(), Some(Token::BiArrow) | Some(Token::Arrow)) {
            c.advance();
        }
        let r = parse_product_type(c, 0)?;
        Ok((None, r))
    }
}

fn parse_correspondence(c: &mut Cursor) -> Result<CorrespondenceDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Correspondence)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let left = parse_product_type(c, 0)?;
    let (center, right) = parse_correspondence_rhs(c)?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let (equations, proofs) = parse_body_equations_proofs(c)?;
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .or_else(|| equations.last().map(|e| e.span.end))
        .unwrap_or(c.current_span().start);
    Ok(CorrespondenceDecl {
        name,
        left,
        right,
        center,
        equations,
        proofs,
        span: start..end,
    })
}

fn expect_sheaf_or_std_arrow(c: &mut Cursor) -> Result<(), ParseError> {
    if c.peek_token() == Some(&Token::SheafArrow) {
        c.advance();
        Ok(())
    } else {
        c.expect_token(&Token::Arrow).map(|_| ())
    }
}

fn parse_sheaf_functor_step(
    c: &mut Cursor,
    object_map: &mut Vec<(String, String)>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Object) => {
            object_map.push(parse_ident_arrow_pair(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_sheaf_functor(c: &mut Cursor) -> Result<SheafFunctorDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::SheafFunctor)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let (source, _) = c.expect_name()?;
    expect_sheaf_or_std_arrow(c)?;
    let (target, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut object_map = Vec::new();
    let mut proofs = Vec::new();
    while parse_sheaf_functor_step(c, &mut object_map, &mut proofs)? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(SheafFunctorDecl {
        name,
        source,
        target,
        object_map,
        proofs,
        span: start..end,
    })
}

// ------------------------------------------------------------
// Phase 6: Three-Level Proof & Lawfulness Parsers
// ------------------------------------------------------------

fn is_theorem_or_verifier_kw(tok: Option<&Token>) -> bool {
    match tok {
        Some(Token::Theorem) => true,
        Some(Token::Ident(s)) => s == "verifier",
        _ => false,
    }
}

fn parse_target_theorem_pair(c: &mut Cursor) -> Result<(String, String), ParseError> {
    c.advance();
    let (target, _) = c.expect_name()?;
    if is_theorem_or_verifier_kw(c.peek_token()) {
        c.advance();
    }
    let (thm, _) = c.expect_name()?;
    Ok((target, thm))
}

fn parse_target_annotation(c: &mut Cursor) -> Result<Option<TargetAnnotation>, ParseError> {
    match c.peek_token() {
        Some(Token::Emits) => {
            c.advance();
            let (target, _) = c.expect_name()?;
            Ok(Some(TargetAnnotation::Emits(target)))
        }
        Some(Token::Requires) => {
            let (target, thm) = parse_target_theorem_pair(c)?;
            Ok(Some(TargetAnnotation::Requires(target, thm)))
        }
        Some(Token::Maps) => {
            let (target, thm) = parse_target_theorem_pair(c)?;
            Ok(Some(TargetAnnotation::Maps(target, thm)))
        }
        _ => Ok(None),
    }
}

fn parse_certify_step(
    c: &mut Cursor,
    conditions: &mut Vec<(String, String)>,
    proofs: &mut Vec<ProofDecl>,
    annotations: &mut Vec<TargetAnnotation>,
) -> Result<bool, ParseError> {
    if let Some(ann) = parse_target_annotation(c)? {
        annotations.push(ann);
        return Ok(true);
    }
    match c.peek_token() {
        Some(Token::Condition) => {
            let (cname, stmt) = parse_named_stmt_clause(c)?;
            conditions.push((cname, stmt.statement));
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_certify(c: &mut Cursor) -> Result<CertifyDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Certify)?;
    let (name, _) = c.expect_name()?;
    let params = if c.peek_token() == Some(&Token::LParen) {
        parse_param_list(c)?
    } else {
        Vec::new()
    };
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut conditions = Vec::new();
    let mut proofs = Vec::new();
    let mut annotations = Vec::new();
    while parse_certify_step(c, &mut conditions, &mut proofs, &mut annotations)? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(CertifyDecl {
        name,
        params,
        conditions,
        proofs,
        annotations,
        span: start..end,
    })
}

fn parse_observe(c: &mut Cursor) -> Result<ObserveDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Observe)?;
    let (name, _) = c.expect_name()?;
    let params = if c.peek_token() == Some(&Token::LParen) {
        parse_param_list(c)?
    } else {
        Vec::new()
    };
    c.expect_token(&Token::Colon)?;
    let stmt = parse_proof_statement(c, &name)?;
    Ok(ObserveDecl {
        name,
        params,
        statement: stmt.statement,
        span: start..stmt.span.end,
    })
}

fn parse_functional(c: &mut Cursor) -> Result<FunctionalDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Functional)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let target_type = parse_type_expr(c, 0)?;
    let end = c.current_span().start;
    Ok(FunctionalDecl {
        name,
        target_type,
        span: start..end,
    })
}

fn parse_forbid_clause(c: &mut Cursor) -> Result<(String, Option<String>), ParseError> {
    c.advance();
    let (fname, _) = c.expect_name()?;
    let scope = if matches!(c.peek_token(), Some(Token::Ident(ref s)) if s == "in") {
        c.advance();
        let (sc, _) = c.expect_name()?;
        Some(sc)
    } else {
        None
    };
    Ok((fname, scope))
}

fn parse_allow_clause(c: &mut Cursor, allows: &mut Vec<String>) -> Result<(), ParseError> {
    c.advance();
    if c.peek_token() == Some(&Token::Only) {
        c.advance();
    }
    while let Some(Token::Ident(_)) = c.peek_token() {
        let (aname, _) = c.expect_name()?;
        allows.push(aname);
    }
    Ok(())
}

fn parse_law_enforcement_step(
    c: &mut Cursor,
    forbids: &mut Vec<(String, Option<String>)>,
    allows: &mut Vec<String>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Forbid) => {
            forbids.push(parse_forbid_clause(c)?);
            Ok(true)
        }
        Some(Token::Allow) => {
            parse_allow_clause(c, allows)?;
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_law_enforcement(c: &mut Cursor) -> Result<LawEnforcementDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Law)?;
    let (name, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut forbids = Vec::new();
    let mut allows = Vec::new();
    let mut proofs = Vec::new();
    while parse_law_enforcement_step(c, &mut forbids, &mut allows, &mut proofs)? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(LawEnforcementDecl {
        name,
        forbids,
        allows,
        proofs,
        span: start..end,
    })
}

fn parse_witness_assignment(c: &mut Cursor) -> Result<(String, Expr), ParseError> {
    c.advance();
    let (wname, _) = c.expect_name()?;
    c.expect_token(&Token::Equals)?;
    let expr = parse_expr(c)?;
    Ok((wname, expr))
}

fn advance_and_expect_name(c: &mut Cursor) -> Result<String, ParseError> {
    c.advance();
    let (prop, _) = c.expect_name()?;
    Ok(prop)
}

fn parse_countermodel_clause(
    c: &mut Cursor,
    witnesses: &mut Vec<(String, Expr)>,
    satisfies: &mut Vec<String>,
    violates: &mut Vec<String>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Witness) => {
            witnesses.push(parse_witness_assignment(c)?);
            Ok(true)
        }
        Some(Token::Satisfies) => {
            satisfies.push(advance_and_expect_name(c)?);
            Ok(true)
        }
        Some(Token::Violates) => {
            violates.push(advance_and_expect_name(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_countermodel_step(
    c: &mut Cursor,
    witnesses: &mut Vec<(String, Expr)>,
    satisfies: &mut Vec<String>,
    violates: &mut Vec<String>,
    proofs: &mut Vec<ProofDecl>,
    annotations: &mut Vec<TargetAnnotation>,
) -> Result<bool, ParseError> {
    if let Some(ann) = parse_target_annotation(c)? {
        annotations.push(ann);
        return Ok(true);
    }
    parse_countermodel_clause(c, witnesses, satisfies, violates, proofs)
}

fn parse_countermodel(c: &mut Cursor) -> Result<CountermodelDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Countermodel)?;
    let (name, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut witnesses = Vec::new();
    let mut satisfies = Vec::new();
    let mut violates = Vec::new();
    let mut proofs = Vec::new();
    let mut annotations = Vec::new();
    while parse_countermodel_step(
        c,
        &mut witnesses,
        &mut satisfies,
        &mut violates,
        &mut proofs,
        &mut annotations,
    )? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(CountermodelDecl {
        name,
        witnesses,
        satisfies,
        violates,
        proofs,
        annotations,
        span: start..end,
    })
}

fn parse_evaluator_step(
    c: &mut Cursor,
    certifiers: &mut Vec<CertifyDecl>,
    observations: &mut Vec<ObserveDecl>,
    proofs: &mut Vec<ProofDecl>,
    annotations: &mut Vec<TargetAnnotation>,
) -> Result<bool, ParseError> {
    if let Some(ann) = parse_target_annotation(c)? {
        annotations.push(ann);
        return Ok(true);
    }
    match c.peek_token() {
        Some(Token::Certify) => {
            certifiers.push(parse_certify(c)?);
            Ok(true)
        }
        Some(Token::Observe) => {
            observations.push(parse_observe(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_evaluator(c: &mut Cursor) -> Result<EvaluatorDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Evaluator)?;
    let (name, _) = c.expect_name()?;
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut certifiers = Vec::new();
    let mut observations = Vec::new();
    let mut proofs = Vec::new();
    let mut annotations = Vec::new();
    while parse_evaluator_step(
        c,
        &mut certifiers,
        &mut observations,
        &mut proofs,
        &mut annotations,
    )? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(EvaluatorDecl {
        name,
        certifiers,
        observations,
        proofs,
        annotations,
        span: start..end,
    })
}

fn parse_observable(c: &mut Cursor) -> Result<ObservableDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Observable)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let type_sig = parse_type_expr(c, 0)?;
    let end = c.current_span().start;
    Ok(ObservableDecl {
        name,
        type_sig,
        span: start..end,
    })
}

// ------------------------------------------------------------
// Phase 7: Theorem Compression & Contracts Parsers
// ------------------------------------------------------------

fn parse_theorem_step(
    c: &mut Cursor,
    statements: &mut Vec<String>,
    python_witnesses: &mut Vec<(String, TypeExpr)>,
    failure_modes: &mut Vec<String>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Statement) => {
            let stmt = parse_keyword_proof_clause(c, &Token::Statement, "statement")?;
            statements.push(stmt.statement);
            Ok(true)
        }
        Some(Token::PythonWitness) => {
            python_witnesses.push(parse_named_type_clause(c)?);
            Ok(true)
        }
        Some(Token::FailureMode) => {
            c.advance();
            let (fm, _) = c.expect_name()?;
            failure_modes.push(fm);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_theorem(c: &mut Cursor) -> Result<TheoremDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Theorem)?;
    let (name, _) = c.expect_name()?;
    let params = if c.peek_token() == Some(&Token::LParen) {
        parse_param_list(c)?
    } else {
        Vec::new()
    };
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut statements = Vec::new();
    let mut python_witnesses = Vec::new();
    let mut failure_modes = Vec::new();
    let mut proofs = Vec::new();
    while parse_theorem_step(
        c,
        &mut statements,
        &mut python_witnesses,
        &mut failure_modes,
        &mut proofs,
    )? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(TheoremDecl {
        name,
        params,
        statements,
        python_witnesses,
        failure_modes,
        proofs,
        span: start..end,
    })
}

fn parse_invalid_if_clause(c: &mut Cursor) -> Result<String, ParseError> {
    c.advance();
    if c.peek_token() == Some(&Token::IfKw) {
        c.advance();
    }
    c.expect_token(&Token::Colon)?;
    Ok(parse_proof_statement(c, "invalid_if")?.statement)
}

fn parse_contract_step(
    c: &mut Cursor,
    obligations: &mut Vec<(String, String)>,
    invalid_ifs: &mut Vec<String>,
    python_witnesses: &mut Vec<(String, TypeExpr)>,
    proofs: &mut Vec<ProofDecl>,
) -> Result<bool, ParseError> {
    match c.peek_token() {
        Some(Token::Obligation) => {
            let (oname, stmt) = parse_named_stmt_clause(c)?;
            obligations.push((oname, stmt.statement));
            Ok(true)
        }
        Some(Token::Invalid) => {
            invalid_ifs.push(parse_invalid_if_clause(c)?);
            Ok(true)
        }
        Some(Token::PythonWitness) => {
            python_witnesses.push(parse_named_type_clause(c)?);
            Ok(true)
        }
        Some(Token::Proof) => {
            proofs.push(parse_proof(c)?);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_contract(c: &mut Cursor) -> Result<ContractDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Contract)?;
    let (name, _) = c.expect_name()?;
    let params = if c.peek_token() == Some(&Token::LParen) {
        parse_param_list(c)?
    } else {
        Vec::new()
    };
    if c.peek_token() == Some(&Token::Where) {
        c.advance();
    }
    let mut obligations = Vec::new();
    let mut invalid_ifs = Vec::new();
    let mut python_witnesses = Vec::new();
    let mut proofs = Vec::new();
    while parse_contract_step(
        c,
        &mut obligations,
        &mut invalid_ifs,
        &mut python_witnesses,
        &mut proofs,
    )? {}
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(ContractDecl {
        name,
        params,
        obligations,
        invalid_ifs,
        python_witnesses,
        proofs,
        span: start..end,
    })
}

// ------------------------------------------------------------
// Phase 8: Duality Parser
// ------------------------------------------------------------

fn expect_biarrow_or_arrow(c: &mut Cursor) -> Result<(), ParseError> {
    if c.peek_token() == Some(&Token::BiArrow) {
        c.advance();
        Ok(())
    } else {
        c.expect_token(&Token::Arrow).map(|_| ())
    }
}

fn parse_duality(c: &mut Cursor) -> Result<DualityDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Duality)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let left = parse_product_type(c, 0)?;
    expect_biarrow_or_arrow(c)?;
    let right = parse_product_type(c, 0)?;
    let proofs = parse_where_proof_list(c)?;
    let end = proofs
        .last()
        .map(|p| p.span.end)
        .unwrap_or(c.current_span().start);
    Ok(DualityDecl {
        name,
        left,
        right,
        proofs,
        span: start..end,
    })
}

// ============================================================
// Body Parsers
// ============================================================

/// Parse mixed section/proof body until next top-level declaration or EOF.
fn parse_body_sections_proofs(
    c: &mut Cursor,
) -> Result<(Vec<SectionDecl>, Vec<ProofDecl>), ParseError> {
    let mut sections = Vec::new();
    let mut proofs = Vec::new();

    loop {
        match c.peek_token() {
            Some(Token::Section) => sections.push(parse_section(c)?),
            Some(Token::Proof) => proofs.push(parse_proof(c)?),
            _ => break,
        }
    }

    Ok((sections, proofs))
}

fn is_keyword_equation_lhs(c: &Cursor, tok: &Token) -> bool {
    if !is_name_keyword(tok) || c.pos + 1 >= c.tokens.len() {
        return false;
    }
    let next = c.tokens[c.pos + 1].token.as_ref().ok();
    matches!(next, Some(Token::LParen) | Some(Token::Equals))
}

/// Parse mixed equation/proof body until next top-level declaration or EOF.
fn parse_body_equations_proofs(
    c: &mut Cursor,
) -> Result<(Vec<Equation>, Vec<ProofDecl>), ParseError> {
    let mut equations = Vec::new();
    let mut proofs = Vec::new();

    loop {
        match c.peek_token() {
            Some(Token::Proof) => proofs.push(parse_proof(c)?),
            Some(Token::Ident(_)) | Some(Token::LParen) | Some(Token::IntLit(_)) => {
                equations.push(parse_equation(c)?);
            }
            // If a name keyword is followed by `(` or `=`, it is the LHS of an equation
            // e.g. `functor(C) = D` or `section(M) = global_section`
            Some(tok) if is_keyword_equation_lhs(c, tok) => {
                equations.push(parse_equation(c)?);
            }
            _ => break,
        }
    }

    Ok((equations, proofs))
}

/// Parse: `section Name : TypeExpr`
fn parse_section(c: &mut Cursor) -> Result<SectionDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Section)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let type_sig = parse_type_expr(c, 0)?;
    let end = c.current_span().start;

    Ok(SectionDecl {
        name,
        type_sig,
        span: start..end,
    })
}

/// Parse: `proof Name : <statement tokens>`
fn parse_proof(c: &mut Cursor) -> Result<ProofDecl, ParseError> {
    let start = c.current_span().start;
    c.expect_token(&Token::Proof)?;
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let stmt = parse_proof_statement(c, &name)?;
    Ok(ProofDecl {
        name,
        statement: stmt.statement,
        span: start..stmt.span.end,
    })
}

fn token_at_offset<'a>(c: &'a Cursor, offset: usize) -> Option<&'a Token> {
    c.tokens.get(c.pos + offset)?.token.as_ref().ok()
}

fn has_token_at_offset(c: &Cursor, offset: usize, expected: &Token) -> bool {
    token_at_offset(c, offset) == Some(expected)
}

fn has_ident_at_offset(c: &Cursor, offset: usize) -> bool {
    matches!(token_at_offset(c, offset), Some(Token::Ident(_)))
}

fn has_ident_then_colon(c: &Cursor) -> bool {
    has_ident_at_offset(c, 1) && has_token_at_offset(c, 2, &Token::Colon)
}

fn is_offset1_colon_terminator(tok: &Token) -> bool {
    matches!(
        tok,
        Token::Left
            | Token::Right
            | Token::Unit
            | Token::Counit
            | Token::Disjoint
            | Token::Execute
            | Token::Statement
            | Token::Tolerance
    )
}

fn is_offset1_ident_terminator(tok: &Token) -> bool {
    matches!(
        tok,
        Token::Object
            | Token::Component
            | Token::Emits
            | Token::Requires
            | Token::Witness
            | Token::Violates
            | Token::Satisfies
            | Token::FailureMode
            | Token::PythonWitness
    )
}

fn is_ident_colon_terminator(tok: &Token) -> bool {
    matches!(
        tok,
        Token::Condition
            | Token::ErrorBound
            | Token::Obligation
            | Token::Boundary
            | Token::Constructor
            | Token::Cover
            | Token::Variable
            | Token::Assume
            | Token::Conclude
            | Token::Forbid
            | Token::Allow
    )
}

fn is_top_level_decl_terminator_kw(tok: &Token) -> bool {
    matches!(
        tok,
        Token::Manifold
            | Token::Morphism
            | Token::Sheaf
            | Token::Adjunction
            | Token::Tensor
            | Token::Orbit
            | Token::Functor
            | Token::Natural
            | Token::Category
            | Token::Network
            | Token::Deploy
            | Token::Operad
            | Token::Bundle
            | Token::Topos
            | Token::Presheaf
            | Token::Cohomology
            | Token::Operator
            | Token::Module
            | Token::Import
            | Token::Structure
            | Token::Involution
            | Token::Sector
            | Token::Diagram
            | Token::Rule
            | Token::Invariant
            | Token::Algebra
            | Token::Complex
            | Token::Proposition
            | Token::Cell
            | Token::Universe
            | Token::Inductive
            | Token::Site
            | Token::Stack
            | Token::Descent
            | Token::Tqft
            | Token::Correspondence
            | Token::SheafFunctor
            | Token::Certify
            | Token::Observe
            | Token::Functional
            | Token::Law
            | Token::Countermodel
            | Token::Evaluator
            | Token::Observable
            | Token::Theorem
            | Token::Contract
            | Token::Duality
    )
}

fn is_name_or_ident_token(tok: Option<&Token>) -> bool {
    match tok {
        Some(Token::Ident(_)) => true,
        Some(t) => is_name_keyword(t),
        None => false,
    }
}

fn has_top_level_decl_follow(c: &Cursor) -> bool {
    if !is_name_or_ident_token(token_at_offset(c, 1)) {
        return false;
    }
    if c.pos + 2 >= c.tokens.len() {
        return true;
    }
    matches!(
        token_at_offset(c, 2),
        Some(Token::Colon)
            | Some(Token::Where)
            | Some(Token::LBrace)
            | Some(Token::LParen)
            | Some(Token::Equals)
            | Some(Token::Arrow)
            | Some(Token::DoubleArrow)
            | Some(Token::SheafArrow)
            | Some(Token::On)
    )
}

fn is_lookahead_proof_terminator(c: &Cursor, tok: &Token) -> bool {
    if is_offset1_colon_terminator(tok) {
        return has_token_at_offset(c, 1, &Token::Colon);
    }
    if is_offset1_ident_terminator(tok) {
        return has_ident_at_offset(c, 1);
    }
    if is_ident_colon_terminator(tok) {
        return has_ident_then_colon(c);
    }
    if is_top_level_decl_terminator_kw(tok) {
        return has_top_level_decl_follow(c);
    }
    false
}

/// Check if the cursor is at a token sequence that terminates the current proof statement.
fn is_proof_statement_terminator(c: &Cursor, brace_depth: usize) -> bool {
    let tok = match c.peek_token() {
        Some(t) => t,
        None => return true,
    };
    match tok {
        Token::EOF | Token::End | Token::Proof => true,
        Token::RBrace if brace_depth == 0 => true,
        Token::Section | Token::Degree => has_token_at_offset(c, 2, &Token::Colon),
        Token::Invalid => has_token_at_offset(c, 1, &Token::IfKw),
        t => is_lookahead_proof_terminator(c, t),
    }
}

/// Consume tokens as a proof statement string until we hit a token that
/// starts a new clause (section, proof, left, right, unit, counit,
/// disjoint, execute) or a new top-level declaration or EOF.
fn parse_proof_statement(c: &mut Cursor, name: &str) -> Result<ProofDecl, ParseError> {
    let start = c.current_span().start;
    let mut statement = String::new();
    let mut end = start;
    let mut brace_depth: usize = 0;

    loop {
        if is_proof_statement_terminator(c, brace_depth) {
            break;
        }

        match c.peek_token() {
            Some(Token::LBrace) => {
                brace_depth += 1;
                statement.push('{');
                statement.push(' ');
                end = c.peek().checked_invariant_dbb96583("checked invariant").span.end;
                c.advance();
            }
            Some(Token::RBrace) => {
                if brace_depth > 0 {
                    brace_depth -= 1;
                    statement.push('}');
                    statement.push(' ');
                    end = c.peek().checked_invariant_dbb96583("checked invariant").span.end;
                    c.advance();
                } else {
                    break;
                }
            }
            Some(Token::Execute) => {
                statement.push_str("execute ");
                end = c.peek().checked_invariant_dbb96583("checked invariant").span.end;
                c.advance();
            }
            Some(tok) => {
                statement.push_str(&token_to_string(tok));
                statement.push(' ');
                end = c.peek().checked_invariant_dbb96583("checked invariant").span.end;
                c.advance();
            }
            None => break,
        }
    }

    Ok(ProofDecl {
        name: name.to_string(),
        statement: statement.trim_end().to_string(),
        span: start..end,
    })
}

// ============================================================
// Type Expression Parser
// ============================================================

/// Parse a type expression: handles products (`A * B`), arrows (`A -> B`),
/// and parameterized types (`Stack(T)`).
///
/// Grammar:
///   type_expr  = product_type ("->" product_type)*
///   product_type = atom_type ("*" atom_type)*
///   atom_type  = Ident ("(" type_expr ("," type_expr)* ")")?
///              | "(" type_expr ")"
fn parse_type_expr(c: &mut Cursor, depth: usize) -> Result<TypeExpr, ParseError> {
    if depth > 128 {
        return Err(ParseError {
            message: "Stack overflow risk: type expression too deep".to_string(),
            span: Some(c.current_span()),
        });
    }
    let left = parse_product_type(c, depth + 1)?;

    if c.peek_token() == Some(&Token::Arrow) {
        c.advance();
        let right = parse_type_expr(c, depth + 1)?;
        Ok(TypeExpr::Arrow(Box::new(left), Box::new(right)))
    } else {
        Ok(left)
    }
}

fn parse_product_type(c: &mut Cursor, depth: usize) -> Result<TypeExpr, ParseError> {
    let mut factors = vec![parse_atom_type(c, depth + 1)?];

    while c.peek_token() == Some(&Token::Product) {
        c.advance();
        factors.push(parse_atom_type(c, depth + 1)?);
    }

    if factors.len() == 1 {
        Ok(factors.pop().checked_invariant_dbb96583("checked invariant"))
    } else {
        Ok(TypeExpr::Product(factors))
    }
}

fn parse_delimited_type_args(
    c: &mut Cursor,
    depth: usize,
    close_tok: &Token,
) -> Result<Vec<TypeExpr>, ParseError> {
    c.advance();
    let mut params = vec![parse_type_expr(c, depth + 1)?];
    while c.peek_token() == Some(&Token::Comma) {
        c.advance();
        params.push(parse_type_expr(c, depth + 1)?);
    }
    c.expect_token(close_tok)?;
    Ok(params)
}

fn parse_atom_type(c: &mut Cursor, depth: usize) -> Result<TypeExpr, ParseError> {
    // Parenthesized type expression
    if c.peek_token() == Some(&Token::LParen) {
        c.advance();
        let inner = parse_type_expr(c, depth + 1)?;
        c.expect_token(&Token::RParen)?;
        return Ok(inner);
    }

    let (name, _) = c.expect_ident()?;

    // Check for type parameters: `Stack(T, U)` or `Set[T, U]`
    if c.peek_token() == Some(&Token::LParen) {
        let params = parse_delimited_type_args(c, depth, &Token::RParen)?;
        Ok(TypeExpr::Parameterized(name, params))
    } else if c.peek_token() == Some(&Token::LBracket) {
        let params = parse_delimited_type_args(c, depth, &Token::RBracket)?;
        Ok(TypeExpr::Parameterized(name, params))
    } else {
        Ok(TypeExpr::Named(name))
    }
}

// ============================================================
// Equation and Expression Parsers
// ============================================================

/// Parse: `name(args) = expr`
fn parse_equation(c: &mut Cursor) -> Result<Equation, ParseError> {
    let start = c.current_span().start;
    let lhs = parse_expr(c)?;
    c.expect_token(&Token::Equals)?;
    let rhs = parse_expr(c)?;
    let end = c.current_span().start;

    Ok(Equation {
        lhs,
        rhs,
        span: start..end,
    })
}

/// Parse an expression: function application, tuples, variables, composition, or infix ops.
///
/// Grammar (precedence low to high):
///   expr       = comp_expr
///   comp_expr  = add_expr (">>>" add_expr)*
///   add_expr   = mul_expr (("+" | "-") mul_expr)*
///   mul_expr   = pow_expr (("*" | "/") pow_expr)*
///   pow_expr   = base_expr ("^" base_expr)?              -- right-associative
///   base_expr  = Ident "(" expr ("," expr)* ")"          -- application
///              | "(" expr ("," expr)+ ")"                -- tuple
///              | "(" expr ")"                            -- parenthesized
///              | IntLit                                   -- integer literal
///              | Ident                                    -- variable
fn parse_expr(c: &mut Cursor) -> Result<Expr, ParseError> {
    let mut left = parse_add_expr(c)?;

    while c.peek_token() == Some(&Token::Compose) {
        c.advance();
        let right = parse_add_expr(c)?;
        left = Expr::Compose(Box::new(left), Box::new(right));
    }

    Ok(left)
}

/// Parse additive expressions: `a + b`, `a - b`
fn parse_add_expr(c: &mut Cursor) -> Result<Expr, ParseError> {
    let mut left = parse_mul_expr(c)?;

    loop {
        let op = match c.peek_token() {
            Some(Token::Plus) => BinOpKind::Add,
            Some(Token::Minus) => BinOpKind::Sub,
            _ => break,
        };
        c.advance();
        let right = parse_mul_expr(c)?;
        left = Expr::BinOp(Box::new(left), op, Box::new(right));
    }

    Ok(left)
}

/// Parse multiplicative expressions: `a * b`, `a / b`
fn parse_mul_expr(c: &mut Cursor) -> Result<Expr, ParseError> {
    let mut left = parse_pow_expr(c)?;

    loop {
        let op = match c.peek_token() {
            Some(Token::Product) => BinOpKind::Mul,
            Some(Token::Slash) => BinOpKind::Div,
            _ => break,
        };
        c.advance();
        let right = parse_pow_expr(c)?;
        left = Expr::BinOp(Box::new(left), op, Box::new(right));
    }

    Ok(left)
}

/// Parse power expressions: `a ^ b` (right-associative)
fn parse_pow_expr(c: &mut Cursor) -> Result<Expr, ParseError> {
    let base = parse_base_expr(c)?;

    if c.peek_token() == Some(&Token::Caret) {
        c.advance();
        let exp = parse_pow_expr(c)?; // right-associative recursion
        Ok(Expr::BinOp(Box::new(base), BinOpKind::Pow, Box::new(exp)))
    } else {
        Ok(base)
    }
}

fn parse_unary_minus_expr(c: &mut Cursor) -> Result<Expr, ParseError> {
    c.advance();
    // `-9223372036854775808`: the magnitude exceeds i64::MAX but the value
    // is i64::MIN, so a minus directly on that literal folds to Int(MIN).
    // Every other minus stays `Neg(..)`.
    if let Some(Token::IntLit(n)) = c.peek_token() {
        let n = *n;
        if n == i64::MIN.unsigned_abs() {
            let val = neg_int_lit_i64(c.current_span(), n)?;
            c.advance();
            return Ok(Expr::Int(val));
        }
    }
    let inner = parse_base_expr(c)?;
    Ok(Expr::Neg(Box::new(inner)))
}

fn parse_paren_or_tuple_expr(c: &mut Cursor) -> Result<Expr, ParseError> {
    c.advance();
    let first = parse_expr(c)?;

    if c.peek_token() == Some(&Token::Comma) {
        // Tuple: (a, b, ...)
        let mut elements = vec![first];
        while c.peek_token() == Some(&Token::Comma) {
            c.advance();
            elements.push(parse_expr(c)?);
        }
        c.expect_token(&Token::RParen)?;
        return Ok(Expr::Tuple(elements));
    }

    c.expect_token(&Token::RParen)?;
    Ok(first)
}

fn parse_call_args(c: &mut Cursor) -> Result<Vec<Expr>, ParseError> {
    c.advance();
    let mut args = Vec::new();
    if c.peek_token() != Some(&Token::RParen) {
        args.push(parse_expr(c)?);
        while c.peek_token() == Some(&Token::Comma) {
            c.advance();
            args.push(parse_expr(c)?);
        }
    }
    c.expect_token(&Token::RParen)?;
    Ok(args)
}

fn parse_base_expr(c: &mut Cursor) -> Result<Expr, ParseError> {
    // Unary minus: -expr
    if c.peek_token() == Some(&Token::Minus) {
        return parse_unary_minus_expr(c);
    }

    // Parenthesized expression or tuple
    if c.peek_token() == Some(&Token::LParen) {
        return parse_paren_or_tuple_expr(c);
    }

    if let Some(Token::IntLit(n)) = c.peek_token() {
        let val = int_lit_i64(c.current_span(), *n)?;
        c.advance();
        return Ok(Expr::Int(val));
    }

    let (name, _) = c.expect_name()?;

    // Function application: f(args)
    if c.peek_token() == Some(&Token::LParen) {
        let args = parse_call_args(c)?;
        Ok(Expr::App(name, args))
    } else {
        Ok(Expr::Var(name))
    }
}

// ============================================================
// Helper Parsers
// ============================================================

/// Parse a parenthesized identifier list: `(a, b, c)` or `(K : Field, V : VectorSpace)`
fn parse_param_list(c: &mut Cursor) -> Result<Vec<String>, ParseError> {
    c.expect_token(&Token::LParen)?;
    let mut params = Vec::new();

    while c.peek_token() != Some(&Token::RParen) && !c.at_end() {
        let (name, _) = c.expect_name()?;
        let param_str = if c.peek_token() == Some(&Token::Colon) {
            c.advance();
            let ty = parse_type_expr(c, 0)?;
            format!("{} : {}", name, ty)
        } else {
            name
        };
        params.push(param_str);
        if c.peek_token() == Some(&Token::Comma) {
            c.advance();
        }
    }

    c.expect_token(&Token::RParen)?;
    Ok(params)
}

/// Parse an adjoint arm: `name : Source -> Target`
///
/// Uses `parse_product_type` because `->` is structural syntax, not a type arrow.
fn parse_adjoint_arm(c: &mut Cursor) -> Result<AdjointArm, ParseError> {
    let (name, _) = c.expect_name()?;
    c.expect_token(&Token::Colon)?;
    let source = parse_product_type(c, 0)?;
    c.expect_token(&Token::Arrow)?;
    let target = parse_product_type(c, 0)?;

    Ok(AdjointArm {
        name,
        source,
        target,
    })
}

/// Keywords that can appear as names in section/proof/morphism declarations.
fn is_name_keyword(tok: &Token) -> bool {
    matches!(
        tok,
        Token::Empty
            | Token::Unit
            | Token::Counit
            | Token::Left
            | Token::Right
            | Token::Disjoint
            | Token::Execute
            | Token::Intersect
            | Token::Forall
            | Token::Exists
            | Token::Object
            | Token::Component
            | Token::Operator
            | Token::Refl
            | Token::Transport
            | Token::Ap
            | Token::J
            | Token::Site
            | Token::Cover
            | Token::Stack
            | Token::Descent
            | Token::Cell
            | Token::Universe
            | Token::Inductive
            | Token::Theorem
            | Token::Contract
            | Token::Certify
            | Token::Observe
            | Token::Functional
            | Token::Evaluator
            | Token::Observable
            | Token::Functor
            | Token::Natural
            | Token::Adjunction
            | Token::Involution
            | Token::Algebra
            | Token::Section
            | Token::ErrorBound
            | Token::Tolerance
            | Token::TypeKw
            | Token::Rule
            | Token::Invariant
            | Token::Complex
            | Token::Proposition
            | Token::Category
            | Token::Topos
            | Token::Bundle
            | Token::Presheaf
            | Token::Cohomology
            | Token::Sheaf
            | Token::Tensor
            | Token::Orbit
            | Token::Manifold
            | Token::Morphism
            | Token::Diagram
            | Token::Sector
            | Token::Structure
            | Token::Boundary
            | Token::Degree
            | Token::Axiom
            | Token::Operation
            | Token::Statement
            | Token::Obligation
            | Token::Condition
            | Token::Witness
            | Token::Countermodel
            | Token::Duality
            | Token::Tqft
            | Token::Correspondence
            | Token::SheafFunctor
            | Token::Constructor
            | Token::As
            | Token::From
            | Token::To
            | Token::On
            | Token::Node
            | Token::Network
            | Token::Deploy
            | Token::Dim
            | Token::DimLower
            | Token::Detect
            | Token::Assume
            | Token::Conclude
            | Token::Variable
            | Token::Forbid
            | Token::Allow
            | Token::Only
            | Token::Emits
            | Token::Requires
            | Token::Maps
            | Token::Satisfies
            | Token::Violates
            | Token::FailureMode
            | Token::PythonWitness
            | Token::Invalid
            | Token::Bound
            | Token::Law
            | Token::Predicate
            | Token::Via
            | Token::Include
            | Token::Partner
            | Token::Connect
    )
}

fn token_str_g1(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Dim => Some("Dim"),
        Token::DimLower => Some("dim"),
        Token::Manifold => Some("manifold"),
        Token::Morphism => Some("morphism"),
        Token::Functor => Some("functor"),
        Token::Adjunction => Some("adjunction"),
        Token::Sheaf => Some("sheaf"),
        Token::Section => Some("section"),
        _ => None,
    }
}

fn token_str_g2(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Proof => Some("proof"),
        Token::Tensor => Some("tensor"),
        Token::Orbit => Some("orbit"),
        Token::Where => Some("where"),
        Token::Operad => Some("operad"),
        Token::Bundle => Some("bundle"),
        Token::Topos => Some("topos"),
        Token::Presheaf => Some("presheaf"),
        _ => None,
    }
}

fn token_str_g3(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Cohomology => Some("cohomology"),
        Token::Operator => Some("operator"),
        Token::Forall => Some("forall"),
        Token::Exists => Some("exists"),
        Token::Left => Some("left"),
        Token::Right => Some("right"),
        Token::Unit => Some("unit"),
        Token::Counit => Some("counit"),
        _ => None,
    }
}

fn token_str_g4(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Disjoint => Some("disjoint"),
        Token::Execute => Some("execute"),
        Token::Intersect => Some("intersect"),
        Token::Empty => Some("empty"),
        Token::Arrow => Some("->"),
        Token::Product => Some("*"),
        Token::Parallel => Some("||"),
        Token::Colon => Some(":"),
        _ => None,
    }
}

fn token_str_g5(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Equals => Some("="),
        Token::NotEquals => Some("!="),
        Token::LParen => Some("("),
        Token::RParen => Some(")"),
        Token::Comma => Some(","),
        Token::End => Some("end"),
        Token::Invariant => Some("invariant"),
        Token::Detect => Some("detect"),
        _ => None,
    }
}

fn token_str_g6(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Object => Some("object"),
        Token::Component => Some("component"),
        Token::Category => Some("category"),
        Token::Natural => Some("natural"),
        Token::DoubleArrow => Some("=>"),
        Token::Compose => Some(">>>"),
        Token::LBrace => Some("{"),
        Token::RBrace => Some("}"),
        _ => None,
    }
}

fn token_str_g7(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Bar => Some("|"),
        Token::Semi => Some(";"),
        Token::LBracket => Some("["),
        Token::RBracket => Some("]"),
        Token::Network => Some("network"),
        Token::Node => Some("node"),
        Token::Deploy => Some("deploy"),
        Token::On => Some("on"),
        _ => None,
    }
}

fn token_str_g8(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Plus => Some("+"),
        Token::Minus => Some("-"),
        Token::Slash => Some("/"),
        Token::Caret => Some("^"),
        Token::Less => Some("<"),
        Token::Greater => Some(">"),
        Token::LessEq => Some("<="),
        Token::GreaterEq => Some(">="),
        _ => None,
    }
}

fn token_str_g9(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::EOF => Some("<EOF>"),
        Token::Module => Some("module"),
        Token::Import => Some("import"),
        Token::TypeKw => Some("type"),
        Token::Structure => Some("structure"),
        Token::Include => Some("include"),
        Token::Partner => Some("partner"),
        Token::Diagram => Some("diagram"),
        _ => None,
    }
}

fn token_str_g10(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Connect => Some("connect"),
        Token::Via => Some("via"),
        Token::Rule => Some("rule"),
        Token::Involution => Some("involution"),
        Token::Sector => Some("sector"),
        Token::Predicate => Some("predicate"),
        Token::Law => Some("law"),
        Token::Bound => Some("bound"),
        _ => None,
    }
}

fn token_str_g11(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Algebra => Some("algebra"),
        Token::Complex => Some("complex"),
        Token::Degree => Some("degree"),
        Token::Boundary => Some("boundary"),
        Token::Axiom => Some("axiom"),
        Token::Operation => Some("operation"),
        Token::Proposition => Some("proposition"),
        Token::Assume => Some("assume"),
        _ => None,
    }
}

fn token_str_g12(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Conclude => Some("conclude"),
        Token::Variable => Some("variable"),
        Token::Certify => Some("certify"),
        Token::Condition => Some("condition"),
        Token::Observe => Some("observe"),
        Token::Functional => Some("functional"),
        Token::Forbid => Some("forbid"),
        Token::Allow => Some("allow"),
        _ => None,
    }
}

fn token_str_g13(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Only => Some("only"),
        Token::As => Some("as"),
        Token::Emits => Some("emits"),
        Token::Requires => Some("requires"),
        Token::Maps => Some("maps"),
        Token::Countermodel => Some("countermodel"),
        Token::Witness => Some("witness"),
        Token::Satisfies => Some("satisfies"),
        _ => None,
    }
}

fn token_str_g14(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Violates => Some("violates"),
        Token::Evaluator => Some("evaluator"),
        Token::Observable => Some("observable"),
        Token::Theorem => Some("theorem"),
        Token::Statement => Some("statement"),
        Token::PythonWitness => Some("python_witness"),
        Token::FailureMode => Some("failure_mode"),
        Token::ErrorBound => Some("error_bound"),
        _ => None,
    }
}

fn token_str_g15(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Tolerance => Some("tolerance"),
        Token::Contract => Some("Contract"),
        Token::Obligation => Some("obligation"),
        Token::Invalid => Some("invalid"),
        Token::IfKw => Some("if"),
        Token::Cell => Some("cell"),
        Token::Universe => Some("universe"),
        Token::Inductive => Some("inductive"),
        _ => None,
    }
}

fn token_str_g16(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Constructor => Some("constructor"),
        Token::Refl => Some("refl"),
        Token::Transport => Some("transport"),
        Token::Ap => Some("ap"),
        Token::J => Some("J"),
        Token::Site => Some("site"),
        Token::Cover => Some("cover"),
        Token::Stack => Some("stack"),
        _ => None,
    }
}

fn token_str_g17(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Descent => Some("descent"),
        Token::Tqft => Some("tqft"),
        Token::From => Some("from"),
        Token::To => Some("to"),
        Token::Correspondence => Some("correspondence"),
        Token::SheafFunctor => Some("sheaf_functor"),
        Token::Duality => Some("duality"),
        Token::Metric => Some("metric"),
        _ => None,
    }
}

fn token_str_g18(tok: &Token) -> Option<&'static str> {
    match tok {
        Token::Repair => Some("repair"),
        Token::TripleArrow => Some("==>"),
        Token::FunctorArrow => Some("=>>"),
        Token::SheafArrow => Some("-->"),
        Token::BiArrow => Some("<->"),
        Token::BackArrow => Some("<-"),
        Token::DoubleColon => Some("::"),
        Token::Dot => Some("."),
        _ => None,
    }
}

/// Convert a token to its string representation for proof statement collection.
fn token_to_string(tok: &Token) -> String {
    if let Token::Ident(s) = tok {
        return s.clone();
    }
    if let Token::IntLit(n) = tok {
        return n.to_string();
    }
    let groups: [fn(&Token) -> Option<&'static str>; 18] = [
        token_str_g1,
        token_str_g2,
        token_str_g3,
        token_str_g4,
        token_str_g5,
        token_str_g6,
        token_str_g7,
        token_str_g8,
        token_str_g9,
        token_str_g10,
        token_str_g11,
        token_str_g12,
        token_str_g13,
        token_str_g14,
        token_str_g15,
        token_str_g16,
        token_str_g17,
        token_str_g18,
    ];
    for group in groups {
        if let Some(s) = group(tok) {
            return s.to_string();
        }
    }
    String::new()
}

// ============================================================
// Tests
// ============================================================

// Origin: omega_engine/crates_rs/auto_p/src/compiler/parser.rs
// Claim: urn:omega:crates_rs:auto-p:parser:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;

    /// Helper: lex then parse.
    fn parse_source(source: &str) -> Result<AtpModule, ParseError> {
        let tokens = tokenize(source);
        parse(&tokens)
    }

    // ----- Manifold -----

    #[test]
    fn test_parse_manifold_basic() {
        let module = parse_source(
            "manifold Natural : Dim(1) where\n  \
             section zero : Natural\n  \
             section succ : Natural -> Natural\n  \
             proof bounded : forall n, dim(n) = 1",
        )
        .unwrap();

        assert_eq!(module.declarations.len(), 1);
        match &module.declarations[0] {
            Declaration::Manifold(m) => {
                assert_eq!(m.name, "Natural");
                assert_eq!(m.dim_bound, 1);
                assert_eq!(m.sections.len(), 2);
                assert_eq!(m.proofs.len(), 1);
                assert_eq!(m.sections[0].name, "zero");
                assert_eq!(m.sections[1].name, "succ");
                assert_eq!(m.proofs[0].name, "bounded");
            }
            other => panic!("expected Manifold, got {:?}", other),
        }
    }

    #[test]
    fn test_manifold_section_type_arrow() {
        let module = parse_source("manifold M : Dim(2) where\n  section f : A -> B").unwrap();

        if let Declaration::Manifold(m) = &module.declarations[0] {
            assert_eq!(m.sections[0].type_sig.base_name(), "->");
            assert_eq!(m.sections[0].type_sig.children().len(), 2);
        } else {
            panic!("expected Manifold");
        }
    }

    // ----- Morphism -----

    #[test]
    fn test_parse_morphism() {
        let module = parse_source(
            "morphism add : Natural * Natural -> Natural where\n  \
             add(zero, n) = n\n  \
             add(succ(m), n) = succ(add(m, n))\n  \
             proof total : forall m n, exists k, add(m, n) = k",
        )
        .unwrap();

        match &module.declarations[0] {
            Declaration::Morphism(m) => {
                assert_eq!(m.name, "add");
                assert_eq!(m.source.base_name(), "*");
                assert_eq!(m.target.base_name(), "Natural");
                assert_eq!(m.equations.len(), 2);
                assert_eq!(m.proofs.len(), 1);
            }
            other => panic!("expected Morphism, got {:?}", other),
        }
    }

    #[test]
    fn test_morphism_equation_structure() {
        let module =
            parse_source("morphism inc : Natural -> Natural where\n  inc(n) = succ(n)").unwrap();

        if let Declaration::Morphism(m) = &module.declarations[0] {
            let eq = &m.equations[0];
            assert!(matches!(&eq.lhs, Expr::App(name, _) if name == "inc"));
            assert!(matches!(&eq.rhs, Expr::App(name, _) if name == "succ"));
        } else {
            panic!("expected Morphism");
        }
    }

    // ----- Sheaf -----

    #[test]
    fn test_parse_sheaf() {
        let module = parse_source(
            "sheaf Stack(T) where\n  \
             section empty : Stack(T)\n  \
             section push : T * Stack(T) -> Stack(T)\n  \
             section pop : Stack(T) -> T * Stack(T)\n  \
             proof inverse : forall t s, pop(push(t, s)) = (t, s)",
        )
        .unwrap();

        match &module.declarations[0] {
            Declaration::Sheaf(s) => {
                assert_eq!(s.name, "Stack");
                assert_eq!(s.type_params, vec!["T"]);
                assert_eq!(s.sections.len(), 3);
                assert_eq!(s.proofs.len(), 1);
                assert_eq!(s.sections[1].name, "push");
            }
            other => panic!("expected Sheaf, got {:?}", other),
        }
    }

    #[test]
    fn test_sheaf_no_type_params() {
        let module = parse_source("sheaf Unit where\n  section val : Unit").unwrap();

        if let Declaration::Sheaf(s) = &module.declarations[0] {
            assert_eq!(s.name, "Unit");
            assert!(s.type_params.is_empty());
        } else {
            panic!("expected Sheaf");
        }
    }

    // ----- Adjunction -----

    #[test]
    fn test_parse_adjunction() {
        let module = parse_source(
            "adjunction FileIO where\n  \
             left open_file : Path -> FileHandle\n  \
             right close_file : FileHandle -> Path\n  \
             unit : forall p, close_file(open_file(p)) = p\n  \
             counit : forall h, open_file(close_file(h)) = h",
        )
        .unwrap();

        match &module.declarations[0] {
            Declaration::Adjunction(a) => {
                assert_eq!(a.name, "FileIO");
                assert_eq!(a.left.name, "open_file");
                assert_eq!(a.left.source.base_name(), "Path");
                assert_eq!(a.left.target.base_name(), "FileHandle");
                assert_eq!(a.right.name, "close_file");
                assert_eq!(a.right.source.base_name(), "FileHandle");
                assert_eq!(a.right.target.base_name(), "Path");
                assert!(a.unit.statement.contains("forall"));
                assert!(a.counit.statement.contains("forall"));
            }
            other => panic!("expected Adjunction, got {:?}", other),
        }
    }

    // ----- Tensor -----

    #[test]
    fn test_parse_tensor() {
        let module = parse_source(
            "tensor parallel(a, b) where\n  \
             disjoint : a intersect b = empty\n  \
             execute : a || b",
        )
        .unwrap();

        match &module.declarations[0] {
            Declaration::Tensor(t) => {
                assert_eq!(t.name, "parallel");
                assert_eq!(t.params, vec!["a", "b"]);
                assert!(t.disjointness_proof.statement.contains("intersect"));
                assert_eq!(t.execute_expr, vec!["a", "b"]);
            }
            other => panic!("expected Tensor, got {:?}", other),
        }
    }

    // ----- Full Module -----

    #[test]
    fn test_parse_full_module() {
        let source = r#"manifold Natural : Dim(1) where
  section zero : Natural
  section succ : Natural -> Natural
  proof bounded : forall n, dim(n) = 1

morphism add : Natural * Natural -> Natural where
  add(zero, n) = n
  add(succ(m), n) = succ(add(m, n))
  proof total : forall m n, exists k, add(m, n) = k

sheaf Stack(T) where
  section empty : Stack(T)
  section push : T * Stack(T) -> Stack(T)
  section pop : Stack(T) -> T * Stack(T)
  proof inverse : forall t s, pop(push(t, s)) = (t, s)

adjunction FileIO where
  left open_file : Path -> FileHandle
  right close_file : FileHandle -> Path
  unit : forall p, close_file(open_file(p)) = p
  counit : forall h, open_file(close_file(h)) = h

tensor parallel(a, b) where
  disjoint : a intersect b = empty
  execute : a || b"#;

        let module = parse_source(source).unwrap();
        assert_eq!(module.declarations.len(), 5);

        assert!(matches!(&module.declarations[0], Declaration::Manifold(_)));
        assert!(matches!(&module.declarations[1], Declaration::Morphism(_)));
        assert!(matches!(&module.declarations[2], Declaration::Sheaf(_)));
        assert!(matches!(
            &module.declarations[3],
            Declaration::Adjunction(_)
        ));
        assert!(matches!(&module.declarations[4], Declaration::Tensor(_)));
    }

    // ----- Type Expressions -----

    #[test]
    fn test_type_expr_simple() {
        let tokens = tokenize("Natural");
        let mut c = Cursor::new(&tokens);
        let ty = parse_type_expr(&mut c, 0).unwrap();
        assert_eq!(ty.base_name(), "Natural");
        assert!(ty.children().is_empty());
    }

    #[test]
    fn test_type_expr_product() {
        let tokens = tokenize("Natural * Natural");
        let mut c = Cursor::new(&tokens);
        let ty = parse_type_expr(&mut c, 0).unwrap();
        assert_eq!(ty.base_name(), "*");
        assert_eq!(ty.children().len(), 2);
    }

    #[test]
    fn test_type_expr_arrow() {
        let tokens = tokenize("Natural -> Natural");
        let mut c = Cursor::new(&tokens);
        let ty = parse_type_expr(&mut c, 0).unwrap();
        assert_eq!(ty.base_name(), "->");
        assert_eq!(ty.children().len(), 2);
    }

    #[test]
    fn test_type_expr_parameterized() {
        let tokens = tokenize("Stack(T)");
        let mut c = Cursor::new(&tokens);
        let ty = parse_type_expr(&mut c, 0).unwrap();
        assert_eq!(ty.base_name(), "Stack");
        assert_eq!(ty.children().len(), 1);
        assert_eq!(ty.children()[0].base_name(), "T");
    }

    #[test]
    fn test_type_expr_product_arrow_precedence() {
        // A * B -> C should parse as (A * B) -> C
        let tokens = tokenize("A * B -> C");
        let mut c = Cursor::new(&tokens);
        let ty = parse_type_expr(&mut c, 0).unwrap();
        assert_eq!(ty.base_name(), "->");
        assert_eq!(ty.children()[0].base_name(), "*");
        assert_eq!(ty.children()[1].base_name(), "C");
    }

    // ----- Expressions -----

    #[test]
    fn test_expr_var() {
        let tokens = tokenize("x");
        let mut c = Cursor::new(&tokens);
        let e = parse_expr(&mut c).unwrap();
        assert_eq!(e, Expr::Var("x".to_string()));
    }

    #[test]
    fn test_expr_app() {
        let tokens = tokenize("succ(n)");
        let mut c = Cursor::new(&tokens);
        let e = parse_expr(&mut c).unwrap();
        assert_eq!(
            e,
            Expr::App("succ".to_string(), vec![Expr::Var("n".to_string())])
        );
    }

    #[test]
    fn test_expr_nested_app() {
        let tokens = tokenize("succ(add(m, n))");
        let mut c = Cursor::new(&tokens);
        let e = parse_expr(&mut c).unwrap();
        assert!(matches!(e, Expr::App(name, _) if name == "succ"));
    }

    #[test]
    fn test_expr_tuple() {
        let tokens = tokenize("(a, b)");
        let mut c = Cursor::new(&tokens);
        let e = parse_expr(&mut c).unwrap();
        assert_eq!(
            e,
            Expr::Tuple(vec![Expr::Var("a".to_string()), Expr::Var("b".to_string()),])
        );
    }

    // ----- Error Cases -----

    #[test]
    fn test_manifold_optional_where() {
        // `where` is optional — a manifold with Dim but no body is valid.
        let module = parse_source("manifold Natural : Dim(1)").unwrap();
        if let Declaration::Manifold(m) = &module.declarations[0] {
            assert_eq!(m.name, "Natural");
            assert_eq!(m.dim_bound, 1);
            assert!(m.sections.is_empty());
        } else {
            panic!("expected Manifold");
        }
    }

    #[test]
    fn test_error_missing_dim() {
        let result = parse_source("manifold Natural : where");
        assert!(result.is_err());
    }

    #[test]
    fn test_error_unexpected_token() {
        let result = parse_source("where");
        assert!(result.is_err());
        assert!(result.unwrap_err().message.contains("expected declaration"));
    }

    #[test]
    fn test_empty_module() {
        let module = parse_source("").unwrap();
        assert!(module.declarations.is_empty());
    }

    // ----- Orbit -----

    #[test]
    fn test_parse_orbit() {
        let module = parse_source(
            "orbit event_loop : State -> State where\n  \
             step(s) = next(s)\n  \
             proof liveness : forall s, exists s2, step(s) = s2",
        )
        .unwrap();

        assert_eq!(module.declarations.len(), 1);
        match &module.declarations[0] {
            Declaration::Orbit(o) => {
                assert_eq!(o.name, "event_loop");
                assert_eq!(o.source.base_name(), "State");
                assert_eq!(o.target.base_name(), "State");
                assert_eq!(o.equations.len(), 1);
                assert_eq!(o.proofs.len(), 1);
                assert_eq!(o.proofs[0].name, "liveness");
            }
            other => panic!("expected Orbit, got {:?}", other),
        }
    }

    #[test]
    fn test_orbit_in_full_module() {
        let source = r#"manifold State : Dim(1) where
  section idle : State
  proof p : ok

orbit event_loop : State -> State where
  step(s) = next(s)
  proof liveness : forall s, exists s2, step(s) = s2"#;

        let module = parse_source(source).unwrap();
        assert_eq!(module.declarations.len(), 2);
        assert!(matches!(&module.declarations[0], Declaration::Manifold(_)));
        assert!(matches!(&module.declarations[1], Declaration::Orbit(_)));
    }

    // =========================================================
    // Malformed Input Tests — Parser must never panic
    // =========================================================

    #[test]
    fn test_malformed_manifold_missing_name() {
        let result = parse_source("manifold : Dim(1) where");
        assert!(result.is_err());
    }

    #[test]
    fn test_malformed_manifold_missing_colon() {
        let result = parse_source("manifold M Dim(1) where");
        assert!(result.is_err());
    }

    #[test]
    fn test_malformed_morphism_missing_arrow() {
        let result = parse_source("morphism f : A B where\n  f(x) = x");
        assert!(result.is_err());
    }

    #[test]
    fn test_malformed_morphism_missing_name() {
        let result = parse_source("morphism : A -> B where\n  f(x) = x");
        assert!(result.is_err());
    }

    #[test]
    fn test_malformed_adjunction_missing_right() {
        let result = parse_source(
            "adjunction Bad where\n  \
             left f : A -> B\n  \
             unit : ok\n  \
             counit : ok",
        );
        assert!(result.is_err());
    }

    #[test]
    fn test_malformed_tensor_missing_disjoint() {
        let result = parse_source(
            "tensor t(a, b) where\n  \
             execute : a || b",
        );
        assert!(result.is_err());
    }

    #[test]
    fn test_malformed_sheaf_unclosed_paren() {
        let result = parse_source("sheaf S(T where\n  section x : S");
        assert!(result.is_err());
    }

    #[test]
    fn test_malformed_equation_missing_equals() {
        let result = parse_source("morphism f : A -> B where\n  f(x) x\n  proof p : ok");
        assert!(result.is_err());
    }

    #[test]
    fn test_malformed_type_unclosed_paren() {
        let result = parse_source("morphism f : Stack(T -> B where\n  f(x) = x\n  proof p : ok");
        assert!(result.is_err());
    }

    #[test]
    fn test_malformed_manifold_unclosed_dim() {
        let result = parse_source("manifold M : Dim(1 where");
        assert!(result.is_err());
    }

    #[test]
    fn test_deeply_nested_type_expr() {
        // Deeply nested but valid: Stack(Stack(Stack(T)))
        let module =
            parse_source("sheaf Deep(T) where\n  section x : Stack(Stack(Stack(T)))").unwrap();
        if let Declaration::Sheaf(s) = &module.declarations[0] {
            let ty = &s.sections[0].type_sig;
            assert_eq!(ty.base_name(), "Stack");
            assert_eq!(ty.children()[0].base_name(), "Stack");
            assert_eq!(ty.children()[0].children()[0].base_name(), "Stack");
            assert_eq!(
                ty.children()[0].children()[0].children()[0].base_name(),
                "T"
            );
        } else {
            panic!("expected Sheaf");
        }
    }

    #[test]
    fn test_complex_product_arrow_type() {
        // (A * B) -> (C * D) in morphism
        let module =
            parse_source("morphism f : A * B -> C * D where\n  f(x, y) = (a, b)\n  proof p : ok")
                .unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            assert_eq!(m.source.base_name(), "*");
            assert_eq!(m.source.children().len(), 2);
            assert_eq!(m.target.base_name(), "*");
            assert_eq!(m.target.children().len(), 2);
        } else {
            panic!("expected Morphism");
        }
    }

    #[test]
    fn test_multiple_equations_morphism() {
        let module = parse_source(
            "morphism fib : Nat -> Nat where\n  \
             fib(zero) = zero\n  \
             fib(one) = one\n  \
             fib(succ(succ(n))) = add(fib(succ(n)), fib(n))\n  \
             proof total : ok",
        )
        .unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            assert_eq!(m.equations.len(), 3);
            assert_eq!(m.proofs.len(), 1);
        } else {
            panic!("expected Morphism");
        }
    }

    #[test]
    fn test_parse_error_has_span() {
        let result = parse_source("manifold M : where");
        let err = result.unwrap_err();
        assert!(err.span.is_some(), "error should carry span: {}", err);
    }

    #[test]
    fn test_parse_error_display() {
        let result = parse_source("manifold M : where");
        let err = result.unwrap_err();
        let msg = format!("{}", err);
        assert!(msg.contains("expected"), "error display: {}", msg);
    }

    #[test]
    fn test_only_whitespace_and_comments() {
        let module = parse_source("   \n\t  // just comments\n  // more").unwrap();
        assert!(module.declarations.is_empty());
    }

    #[test]
    fn test_multiple_manifolds() {
        let module = parse_source(
            "manifold A : Dim(1) where\n  section x : A\n  proof pa : ok\n\n\
             manifold B : Dim(2) where\n  section y : B\n  proof pb : ok\n\n\
             manifold C : Dim(3) where\n  section z : C\n  proof pc : ok",
        )
        .unwrap();
        assert_eq!(module.declarations.len(), 3);
    }

    #[test]
    fn test_manifold_many_sections() {
        let module = parse_source(
            "manifold Big : Dim(4) where\n  \
             section a : Big\n  \
             section b : Big\n  \
             section c : Big\n  \
             section d : Big\n  \
             section e : Big\n  \
             proof p : ok",
        )
        .unwrap();
        if let Declaration::Manifold(m) = &module.declarations[0] {
            assert_eq!(m.sections.len(), 5);
        } else {
            panic!("expected Manifold");
        }
    }

    #[test]
    fn test_expr_empty_arg_list() {
        // f() should parse as App("f", [])
        let tokens = tokenize("f()");
        let mut c = Cursor::new(&tokens);
        let e = parse_expr(&mut c).unwrap();
        assert_eq!(e, Expr::App("f".to_string(), vec![]));
    }

    #[test]
    fn test_integer_literal_not_valid_identifier() {
        // "42" alone is not a valid declaration start
        let result = parse_source("42");
        assert!(result.is_err());
    }

    #[test]
    fn test_error_token_in_stream() {
        // A lexer error token (e.g. '@') should cause a parse error, not a panic
        let result = parse_source("manifold M @ Dim(1) where");
        assert!(result.is_err());
    }

    // ─── Category boundary tests (Sprint 308-0, STORY-308-0-002) ───────────

    #[test]
    fn test_category_objects_and_proof() {
        let module =
            parse_source("category C where\n  object A\n  object B\n  proof p : ok").unwrap();
        assert_eq!(module.declarations.len(), 1);
        if let Declaration::Category(c) = &module.declarations[0] {
            assert_eq!(c.objects.len(), 2);
            assert!(c.morphisms.is_empty());
            assert_eq!(c.proofs.len(), 1);
        } else {
            panic!("expected Category");
        }
    }

    #[test]
    fn test_category_followed_by_toplevel_morphism() {
        // Category must NOT consume the following morphism declaration
        let module = parse_source(
            "category C where\n  object A\n  object B\n  proof p : ok\n\n\
             morphism f : A -> B where\n  f(x) = x\n  proof total : ok",
        )
        .unwrap();
        assert_eq!(
            module.declarations.len(),
            2,
            "expected 2 declarations (category + morphism)"
        );
        assert!(matches!(&module.declarations[0], Declaration::Category(_)));
        assert!(matches!(&module.declarations[1], Declaration::Morphism(_)));
    }

    #[test]
    fn test_category_followed_by_category() {
        let module = parse_source(
            "category A where\n  object X\n  proof pa : ok\n\n\
             category B where\n  object Y\n  proof pb : ok",
        )
        .unwrap();
        assert_eq!(module.declarations.len(), 2);
        assert!(matches!(&module.declarations[0], Declaration::Category(_)));
        assert!(matches!(&module.declarations[1], Declaration::Category(_)));
    }

    #[test]
    fn test_category_objects_only_no_proof() {
        // Category with only objects and no proof — should still parse
        let module = parse_source("category C where\n  object A\n  object B").unwrap();
        assert_eq!(module.declarations.len(), 1);
        if let Declaration::Category(c) = &module.declarations[0] {
            assert_eq!(c.objects.len(), 2);
            assert!(c.proofs.is_empty());
        } else {
            panic!("expected Category");
        }
    }

    #[test]
    fn test_category_brace_with_morphisms() {
        // Brace-delimited category accepts embedded morphisms
        let module = parse_source(
            "category Grp {\n  object G\n  object H\n  morphism phi : G -> H where\n    phi(g) = h\n    proof surj : ok\n}",
        )
        .unwrap();
        assert_eq!(module.declarations.len(), 1);
        if let Declaration::Category(c) = &module.declarations[0] {
            assert_eq!(c.objects.len(), 2);
            assert_eq!(c.morphisms.len(), 1);
            assert_eq!(c.morphisms[0].name, "phi");
        } else {
            panic!("expected Category");
        }
    }

    #[test]
    fn test_category_with_end() {
        // end-terminated category (no morphisms in where form, but end accepted)
        let module =
            parse_source("category C where\n  object A\n  object B\n  proof p : ok\nend").unwrap();
        assert_eq!(module.declarations.len(), 1);
        if let Declaration::Category(c) = &module.declarations[0] {
            assert_eq!(c.objects.len(), 2);
        } else {
            panic!("expected Category");
        }
    }

    // ─── Functor boundary tests (Sprint 308-0, STORY-308-0-003) ────────────

    #[test]
    fn test_functor_object_and_morphism_mappings() {
        let module =
            parse_source("functor F : C -> D where\n  object A -> B\n  morphism f -> g").unwrap();
        assert_eq!(module.declarations.len(), 1);
        if let Declaration::Functor(f) = &module.declarations[0] {
            assert_eq!(f.object_map.len(), 1);
            assert_eq!(f.morphism_map.len(), 1);
            assert_eq!(f.morphism_map[0], ("f".to_string(), "g".to_string()));
        } else {
            panic!("expected Functor");
        }
    }

    #[test]
    fn test_functor_followed_by_toplevel_morphism() {
        // Functor must NOT consume a following `morphism name : Type -> Type where`
        let module = parse_source(
            "functor F : C -> D where\n  object A -> B\n  morphism f -> g\n\n\
             morphism h : X -> Y where\n  h(x) = x\n  proof total : ok",
        )
        .unwrap();
        assert_eq!(
            module.declarations.len(),
            2,
            "expected 2 declarations (functor + morphism)"
        );
        assert!(matches!(&module.declarations[0], Declaration::Functor(_)));
        assert!(matches!(&module.declarations[1], Declaration::Morphism(_)));
    }

    #[test]
    fn test_functor_followed_by_functor() {
        let module = parse_source(
            "functor F : A -> B where\n  object X -> Y\n\n\
             functor G : B -> C where\n  object Y -> Z",
        )
        .unwrap();
        assert_eq!(module.declarations.len(), 2);
        assert!(matches!(&module.declarations[0], Declaration::Functor(_)));
        assert!(matches!(&module.declarations[1], Declaration::Functor(_)));
    }

    #[test]
    fn test_functor_empty_body() {
        // Functor with no mappings — should still parse
        let module = parse_source("functor F : C -> D where").unwrap();
        assert_eq!(module.declarations.len(), 1);
        if let Declaration::Functor(f) = &module.declarations[0] {
            assert!(f.object_map.is_empty());
            assert!(f.morphism_map.is_empty());
        } else {
            panic!("expected Functor");
        }
    }

    // ─── Infix expression tests (equation parser fix) ───────────────────

    #[test]
    fn test_bare_equation_a_plus_b() {
        // The "a + b = c" case that previously failed
        let module =
            parse_source("morphism f : A -> B where\n  a + b = c\n  proof p : ok").unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            assert_eq!(m.equations.len(), 1);
            let eq = &m.equations[0];
            assert!(matches!(&eq.lhs, Expr::BinOp(_, BinOpKind::Add, _)));
            assert!(matches!(&eq.rhs, Expr::Var(name) if name == "c"));
        } else {
            panic!("expected Morphism");
        }
    }

    #[test]
    fn test_bare_variable_equation() {
        // "x = y" without function application
        let module = parse_source("morphism f : A -> B where\n  x = y\n  proof p : ok").unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            assert_eq!(m.equations.len(), 1);
            assert!(matches!(&m.equations[0].lhs, Expr::Var(name) if name == "x"));
            assert!(matches!(&m.equations[0].rhs, Expr::Var(name) if name == "y"));
        } else {
            panic!("expected Morphism");
        }
    }

    #[test]
    fn test_infix_precedence() {
        // a + b * c should parse as a + (b * c)
        let tokens = tokenize("a + b * c");
        let mut c = Cursor::new(&tokens);
        let e = parse_expr(&mut c).unwrap();
        // Top level should be Add
        assert!(matches!(&e, Expr::BinOp(_, BinOpKind::Add, _)));
        if let Expr::BinOp(left, BinOpKind::Add, right) = &e {
            assert!(matches!(left.as_ref(), Expr::Var(n) if n == "a"));
            assert!(matches!(right.as_ref(), Expr::BinOp(_, BinOpKind::Mul, _)));
        }
    }

    #[test]
    fn test_infix_power_right_associative() {
        // a ^ b ^ c should parse as a ^ (b ^ c)
        let tokens = tokenize("a ^ b ^ c");
        let mut c = Cursor::new(&tokens);
        let e = parse_expr(&mut c).unwrap();
        if let Expr::BinOp(base, BinOpKind::Pow, exp) = &e {
            assert!(matches!(base.as_ref(), Expr::Var(n) if n == "a"));
            // exp should be b ^ c
            assert!(matches!(exp.as_ref(), Expr::BinOp(_, BinOpKind::Pow, _)));
        } else {
            panic!("expected Pow, got {:?}", e);
        }
    }

    #[test]
    fn test_hamiltonian_equation() {
        // H(psi) = kinetic(psi) + potential(psi) — the physics use case
        let module = parse_source(
            "operator H : Space -> Space where\n  \
             H(psi) = kinetic(psi) + potential(psi)\n  \
             proof hermitian : ok",
        )
        .unwrap();
        if let Declaration::Operator(op) = &module.declarations[0] {
            assert_eq!(op.equations.len(), 1);
            let eq = &op.equations[0];
            assert!(matches!(&eq.lhs, Expr::App(name, _) if name == "H"));
            assert!(matches!(&eq.rhs, Expr::BinOp(_, BinOpKind::Add, _)));
        } else {
            panic!("expected Operator");
        }
    }

    #[test]
    fn test_mixed_app_and_infix() {
        // f(x) + g(y) = h(x, y)
        let module =
            parse_source("morphism m : A -> B where\n  f(x) + g(y) = h(x, y)\n  proof p : ok")
                .unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            assert_eq!(m.equations.len(), 1);
            assert!(matches!(
                &m.equations[0].lhs,
                Expr::BinOp(_, BinOpKind::Add, _)
            ));
            assert!(matches!(&m.equations[0].rhs, Expr::App(name, _) if name == "h"));
        } else {
            panic!("expected Morphism");
        }
    }

    #[test]
    fn test_cohomology_bare_equation() {
        // cohomology requires `: Source -> Target` signature
        let module = parse_source(
            "cohomology C : Chain -> Cochain where\n  delta(sigma) = sum(edges)\n  proof p : ok",
        )
        .unwrap();
        if let Declaration::Cohomology(ch) = &module.declarations[0] {
            assert_eq!(ch.equations.len(), 1);
        } else {
            panic!("expected Cohomology");
        }
    }

    #[test]
    fn test_integer_in_equation() {
        // f(x) = 0 — integer literal on RHS
        let module = parse_source("morphism f : A -> B where\n  f(x) = 0\n  proof p : ok").unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            assert_eq!(m.equations.len(), 1);
            assert!(matches!(&m.equations[0].rhs, Expr::Int(0)));
        } else {
            panic!("expected Morphism");
        }
    }

    // ----- Integer literal range policy (tokenizer -> AST) -----

    /// Parse `f(x) = <literal>` and return the right-hand side.
    fn rhs_of_literal(literal: &str) -> Result<(String, Expr), ParseError> {
        let src = format!("morphism f : A -> B where\n  f(x) = {literal}\n  proof p : ok");
        let module = parse_source(&src)?;
        match &module.declarations[0] {
            Declaration::Morphism(m) => Ok((src, m.equations[0].rhs.clone())),
            _ => panic!("expected Morphism"),
        }
    }

    fn degree_of(literal: &str) -> Result<i64, ParseError> {
        let src = format!("complex C where\n  degree {literal} : X\n  proof p : ok");
        let module = parse_source(&src)?;
        match &module.declarations[0] {
            Declaration::Complex(cx) => Ok(cx.degrees[0].0),
            _ => panic!("expected Complex"),
        }
    }

    #[test]
    fn test_int_literal_in_i64_keeps_its_value() {
        assert_eq!(rhs_of_literal("0").unwrap().1, Expr::Int(0));
        assert_eq!(rhs_of_literal("9223372036854775807").unwrap().1, Expr::Int(i64::MAX));
        // A minus directly on 2^63 is the one case that folds: its value is i64::MIN.
        assert_eq!(rhs_of_literal("-9223372036854775808").unwrap().1, Expr::Int(i64::MIN));
        // Every other minus keeps the Neg shape.
        assert_eq!(
            rhs_of_literal("-9223372036854775807").unwrap().1,
            Expr::Neg(Box::new(Expr::Int(i64::MAX)))
        );
    }

    #[test]
    fn test_int_literal_above_i64_max_is_a_range_error_not_a_wrapped_value() {
        // 2^63 wrapped to Int(i64::MIN) and u64::MAX wrapped to Int(-1) before the
        // checked conversion.
        for literal in [
            "9223372036854775808",
            "9223372036854775809",
            "10000000000000000000",
            "18446744073709551615",
        ] {
            let err = rhs_of_literal(literal).expect_err(literal);
            assert!(err.message.contains("out of range"), "{literal}: {}", err.message);
            assert!(err.message.contains(literal), "{literal}: {}", err.message);
            // The span is the literal itself.
            let src = format!("morphism f : A -> B where\n  f(x) = {literal}\n  proof p : ok");
            let start = src.find(literal).unwrap();
            assert_eq!(err.span, Some(start..start + literal.len()), "{literal}");
        }
    }

    #[test]
    fn test_negated_literal_below_i64_min_is_a_range_error() {
        for literal in ["-9223372036854775809", "-18446744073709551615"] {
            let err = rhs_of_literal(literal).expect_err(literal);
            assert!(err.message.contains("out of range"), "{literal}: {}", err.message);
        }
        // Negation of a parenthesised 2^63 is not the folded form; it is refused too.
        assert!(rhs_of_literal("-(9223372036854775808)").is_err());
    }

    #[test]
    fn test_literal_beyond_u64_is_refused_by_the_lexer_route() {
        // 20 digits above u64::MAX, and 21 digits: the lexer reports NumericOverflow.
        for literal in ["18446744073709551616", "123456789012345678901"] {
            assert!(rhs_of_literal(literal).is_err(), "{literal}");
        }
    }

    #[test]
    fn test_degree_literal_range() {
        assert_eq!(degree_of("0").unwrap(), 0);
        assert_eq!(degree_of("9223372036854775807").unwrap(), i64::MAX);
        assert_eq!(degree_of("-9223372036854775807").unwrap(), -i64::MAX);
        // The magnitude 2^63 negates to i64::MIN without overflow.
        assert_eq!(degree_of("-9223372036854775808").unwrap(), i64::MIN);
        for literal in ["9223372036854775808", "18446744073709551615", "-9223372036854775809"] {
            let err = degree_of(literal).expect_err(literal);
            assert!(err.message.contains("out of range"), "{literal}: {}", err.message);
        }
    }

    #[test]
    fn test_usize_literal_conversion_is_checked() {
        assert_eq!(int_lit_usize(0..0, 7), Ok(7));
        assert_eq!(int_lit_usize(0..0, usize::MAX as u64), Ok(usize::MAX));
        #[cfg(target_pointer_width = "32")]
        assert!(int_lit_usize(0..0, u64::MAX).is_err());
    }

    #[test]
    fn test_existing_app_equations_still_work() {
        // Ensure the original f(x) = g(x) form still parses correctly
        let module = parse_source(
            "morphism add : Nat -> Natural where\n  \
             add(zero, n) = n\n  \
             add(succ(m), n) = succ(add(m, n))\n  \
             proof total : forall m n, exists k, add(m, n) = k",
        )
        .unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            assert_eq!(m.equations.len(), 2);
            assert_eq!(m.proofs.len(), 1);
        } else {
            panic!("expected Morphism");
        }
    }

    #[test]
    fn test_parse_neg_variable() {
        // -x should parse as Neg(Var("x"))
        let module =
            parse_source("morphism f : A -> B where\n  f(x) = -x\n  proof p : ok").unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            assert!(
                matches!(&m.equations[0].rhs, Expr::Neg(inner) if matches!(inner.as_ref(), Expr::Var(n) if n == "x"))
            );
        } else {
            panic!("expected Morphism");
        }
    }

    #[test]
    fn test_parse_neg_function_app() {
        // -f(x) should parse as Neg(App("f", [Var("x")]))
        let module =
            parse_source("morphism g : A -> B where\n  g(x) = -h(x)\n  proof p : ok").unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            assert!(
                matches!(&m.equations[0].rhs, Expr::Neg(inner) if matches!(inner.as_ref(), Expr::App(n, _) if n == "h"))
            );
        } else {
            panic!("expected Morphism");
        }
    }

    #[test]
    fn test_parse_neg_in_binop() {
        // a + -b should parse as BinOp(Var(a), Add, Neg(Var(b)))
        let module =
            parse_source("morphism f : A -> B where\n  f(x) = a + -b\n  proof p : ok").unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            match &m.equations[0].rhs {
                Expr::BinOp(_, BinOpKind::Add, rhs) => {
                    assert!(matches!(rhs.as_ref(), Expr::Neg(_)));
                }
                other => panic!("expected BinOp(_, Add, Neg(_)), got {:?}", other),
            }
        } else {
            panic!("expected Morphism");
        }
    }

    #[test]
    fn test_parse_neg_mul_expr() {
        // -E * psi should parse as BinOp(Neg(Var(E)), Mul, Var(psi))
        let module =
            parse_source("morphism f : A -> B where\n  f(x) = -E * psi\n  proof p : ok").unwrap();
        if let Declaration::Morphism(m) = &module.declarations[0] {
            match &m.equations[0].rhs {
                Expr::BinOp(lhs, BinOpKind::Mul, _rhs) => {
                    assert!(matches!(lhs.as_ref(), Expr::Neg(_)));
                }
                other => panic!("expected BinOp(Neg(_), Mul, _), got {:?}", other),
            }
        } else {
            panic!("expected Morphism");
        }
    }

    #[test]
    fn test_parse_module_and_import() {
        let src = r#"
            module TestModule
            import MathCore
            import Geometry.Differential
        "#;
        let module = parse_source(src).unwrap();
        assert_eq!(module.declarations.len(), 3);
        match &module.declarations[0] {
            Declaration::Module(m) => assert_eq!(m.name, "TestModule"),
            _ => panic!("expected Module"),
        }
        match &module.declarations[1] {
            Declaration::Import(i) => assert_eq!(i.path, vec!["MathCore"]),
            _ => panic!("expected Import"),
        }
        match &module.declarations[2] {
            Declaration::Import(i) => assert_eq!(i.path, vec!["Geometry", "Differential"]),
            _ => panic!("expected Import"),
        }
    }

    #[test]
    fn test_parse_type_and_structure() {
        let src = r#"
            type Point
            type State[T] = T
            structure Group[G] where
                include Monoid
                section mul : G * G -> G
                proof assoc : forall a b c, mul(mul(a, b), c) = mul(a, mul(b, c))
        "#;
        let module = parse_source(src).unwrap();
        assert_eq!(module.declarations.len(), 3);
        match &module.declarations[0] {
            Declaration::Type(t) => {
                assert_eq!(t.name, "Point");
                assert!(t.definition.is_none());
            }
            _ => panic!("expected Type"),
        }
        match &module.declarations[1] {
            Declaration::Type(t) => {
                assert_eq!(t.name, "State");
                assert_eq!(t.type_params, vec!["T"]);
                assert!(t.definition.is_some());
            }
            _ => panic!("expected Type"),
        }
        match &module.declarations[2] {
            Declaration::Structure(s) => {
                assert_eq!(s.name, "Group");
                assert_eq!(s.type_params, vec!["G"]);
                assert_eq!(s.includes, vec!["Monoid"]);
                assert_eq!(s.sections.len(), 1);
                assert_eq!(s.proofs.len(), 1);
            }
            _ => panic!("expected Structure"),
        }
    }

    #[test]
    fn test_parse_algebra_and_complex() {
        let src = r#"
            algebra LieAlgebra where
                carrier : V
                operation bracket : V * V -> V
                axiom anti_sym : bracket(x, y) = -bracket(y, x)
                proof p1 : ok

            complex deRham where
                degree 0 : Omega0
                degree 1 : Omega1
                degree 2 : Omega2
                boundary d0 : Omega0 -> Omega1
                boundary d1 : Omega1 -> Omega2
                proof d_squared : d1(d0(x)) = 0
        "#;
        let module = parse_source(src).unwrap();
        assert_eq!(module.declarations.len(), 2);
        match &module.declarations[0] {
            Declaration::Algebra(a) => {
                assert_eq!(a.name, "LieAlgebra");
                assert_eq!(a.operations.len(), 1);
                assert_eq!(a.axioms.len(), 1);
                assert_eq!(a.proofs.len(), 1);
            }
            _ => panic!("expected Algebra"),
        }
        match &module.declarations[1] {
            Declaration::Complex(c) => {
                assert_eq!(c.name, "deRham");
                assert_eq!(c.degrees.len(), 3);
                assert_eq!(c.degrees[0].0, 0);
                assert_eq!(c.degrees[1].0, 1);
                assert_eq!(c.degrees[2].0, 2);
                assert_eq!(c.boundaries.len(), 2);
                assert_eq!(c.proofs.len(), 1);
            }
            _ => panic!("expected Complex"),
        }
    }

    #[test]
    fn test_parse_three_level_proof_and_governance() {
        let src = r#"
            certify InvariantHold where
                condition c1 : x > 0
                emits RuntimeOracle
                proof prf : ok

            observe ThermalDrift : x > 0

            functional Phi1 : Space -> Boundary

            countermodel NonSeparableTopology where
                witness pt = 0
                violates HausdorffAxiom
                proof p : ok

            theorem EulerPoincare where
                statement : chi(M) = 2
                failure_mode TearDetected
                proof p : exact_integral

            Contract ExactSequence where
                obligation ob1 : im_eq_ker
                proof p : diagram_chase
        "#;
        let module = parse_source(src).unwrap();
        assert_eq!(module.declarations.len(), 6);
        match &module.declarations[0] {
            Declaration::Certify(c) => {
                assert_eq!(c.name, "InvariantHold");
                assert_eq!(c.conditions.len(), 1);
                assert_eq!(c.conditions[0].0, "c1");
                assert_eq!(c.annotations.len(), 1);
            }
            _ => panic!("expected Certify"),
        }
        match &module.declarations[1] {
            Declaration::Observe(o) => {
                assert_eq!(o.name, "ThermalDrift");
                assert_eq!(o.statement, "x > 0");
            }
            _ => panic!("expected Observe"),
        }
        match &module.declarations[2] {
            Declaration::Functional(f) => {
                assert_eq!(f.name, "Phi1");
            }
            _ => panic!("expected Functional"),
        }
        match &module.declarations[3] {
            Declaration::Countermodel(cm) => {
                assert_eq!(cm.name, "NonSeparableTopology");
                assert_eq!(cm.witnesses.len(), 1);
                assert_eq!(cm.witnesses[0].0, "pt");
                assert_eq!(cm.violates, vec!["HausdorffAxiom"]);
            }
            _ => panic!("expected Countermodel"),
        }
        match &module.declarations[4] {
            Declaration::Theorem(th) => {
                assert_eq!(th.name, "EulerPoincare");
                assert_eq!(th.statements.len(), 1);
                assert_eq!(th.failure_modes, vec!["TearDetected"]);
            }
            _ => panic!("expected Theorem"),
        }
        match &module.declarations[5] {
            Declaration::Contract(ct) => {
                assert_eq!(ct.name, "ExactSequence");
                assert_eq!(ct.obligations.len(), 1);
                assert_eq!(ct.obligations[0].0, "ob1");
            }
            _ => panic!("expected Contract"),
        }
    }

    #[test]
    fn test_parse_higher_structures() {
        let src = r#"
            cell Simplex2 : S1 => S1

            tqft ChernSimons from Cob(3) to Hilb where
                proof unitary : ok

            correspondence GeometricLanglands : BunG <-> LocSys where
                proof dual : ok

            duality S_Duality : TypeIIB <-> TypeIIB where
                proof p : ok
        "#;
        let module = parse_source(src).unwrap();
        assert_eq!(module.declarations.len(), 4);
        assert!(matches!(&module.declarations[0], Declaration::Cell(_)));
        assert!(matches!(&module.declarations[1], Declaration::Tqft(_)));
        assert!(matches!(&module.declarations[2], Declaration::Correspondence(_)));
        assert!(matches!(&module.declarations[3], Declaration::Duality(_)));
    }

    #[test]
    fn test_fail_closed_quarantine_metric_rejected() {
        let src = "metric L2Norm where val = 0";
        let res = parse_source(src);
        assert!(res.is_err(), "metric token must be rejected fail-closed");
        let err = res.err().unwrap();
        assert!(
            err.message.contains("Section 15 Quarantine"),
            "Error must explicitly cite Section 15 Quarantine invariant, got: {}",
            err.message
        );
    }

    #[test]
    fn test_fail_closed_quarantine_repair_rejected() {
        let src = "repair AutoHeuristic where patch = true";
        let res = parse_source(src);
        assert!(res.is_err(), "repair token must be rejected fail-closed");
        let err = res.err().unwrap();
        assert!(
            err.message.contains("Section 15 Quarantine"),
            "Error must explicitly cite Section 15 Quarantine invariant, got: {}",
            err.message
        );
    }
}
