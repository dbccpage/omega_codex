//! Parser π Architecture
//!
//! Formal rule:
//! π is deterministic.
//! N is not trusted.
//! Only canonical DSL enters π.
//!
//! Pipeline:
//! τ_raw -> N(τ_raw) -> τ_DSL -> Ext(τ_DSL) -> canonicalize -> AST -> π(AST) = (P, ω₁)

use std::collections::HashMap;

/// Untrusted raw trace input
pub struct Trace {
    pub raw_data: String,
}

/// Untrusted normalized DSL block
pub struct DslBlock {
    pub dsl_content: String,
}

/// Canonical syntax tree node
pub struct AstNode {
    pub id: usize,
    pub kind: String,
}

/// Canonical syntax tree edge
pub struct AstEdge {
    pub source: usize,
    pub target: usize,
    pub relation: String,
}

/// The rigorously canonicalized syntax tree.
/// Only this type is permitted to enter the deterministic π evaluation.
pub struct CanonicalAst {
    pub nodes: Vec<AstNode>,
    pub edges: Vec<AstEdge>,
}

/// Relational Carrier Graph (P)
pub struct GraphP {
    pub vertices: Vec<usize>,
    pub adjacency: Vec<(usize, usize)>,
}

/// Local Incompatibility Field (ω₁)
pub struct Omega1 {
    pub defect_field: HashMap<usize, f64>,
}

/// Tracks the magnitude of unresolved structural violations
pub struct ViolationWeight {
    pub weight: f64,
}

/// Execution manifest logging the deterministic output
pub struct ParserManifest {
    pub ast_hash: String,
    pub graph_hash: String,
}

// -----------------------------------------------------------------------------
// Minimum Certifiers
// These traits establish the strict boundary conditions for the pipeline.
// Do NOT certify "true obstruction preservation".
// Certify ONLY: same canonical AST => same (P, ω₁)
// -----------------------------------------------------------------------------

/// Certifies that the mapping from CanonicalAst to (GraphP, Omega1) is strictly deterministic.
pub trait ParserDeterminism {
    fn is_deterministic(&self, ast: &CanonicalAst) -> bool;
}

/// Certifies that structural variations in DSL normalize to identical canonical ASTs.
pub trait CanonicalEquivalence {
    fn equivalent(&self, ast_a: &CanonicalAst, ast_b: &CanonicalAst) -> bool;
}

/// Certifies that the untrusted DSL maps to a well-formed parse tree.
pub trait DslWellFormedness {
    fn is_well_formed(&self, dsl: &DslBlock) -> bool;
}

/// Certifies that the evaluated ω₁ weights are physically admissible.
pub trait OmegaWeightAdmissibility {
    fn is_admissible(&self, omega: &Omega1) -> bool;
}

/// Certifies that the emitted GraphP respects the fundamental causal carrier constraints.
pub trait GraphWellFormedness {
    fn is_valid_carrier(&self, graph: &GraphP) -> bool;
}

// -----------------------------------------------------------------------------
// Formal Pipeline Definition
// -----------------------------------------------------------------------------

pub trait PiPipeline {
    /// N(τ_raw) - Untrusted normalizer
    fn normalize_trace(&self, trace: Trace) -> DslBlock;

    /// Ext(τ_DSL) -> canonicalize
    fn canonicalize(&self, dsl: DslBlock) -> CanonicalAst;

    /// π(AST) = (P, ω₁)
    /// Deterministic mapping. ONLY accepts CanonicalAst.
    fn pi_evaluate(&self, ast: &CanonicalAst) -> (GraphP, Omega1);
}
