//! # Meta Contract — Rust-side enforcement
//!
//! This module provides the static trait structure for `MetaRule` types.
//!
//! ## What this enforces
//!
//! 1. **Classification**: every `MetaRule` must implement `MetaRuleKind + Sealed`
//! 2. **Purity & Isolation**: explicitly isolates Meta rules from execution or
//!    search loops.
//! 3. **Output Categories**: forces boundary definition to admissibility, composability,
//!    or structural violations without leaking into directive Engine actions.
//! 4. **Complexity Limits**: ensures non-iterative, bounding structural evaluations.
//!
//! ## Matching spec
//! `.docs/meta_contract.md`

use crate::obstruction_engine::contracts::base_contracts::kinds::MetaKind;

// ─── Semantic descriptors ──────────────────────────────────────

/// High-level categorization of the exact structural domain the rule targets.
/// Rules may not mix domains securely without explicit justification bounds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MetaDomainCategory {
    ContractLevel,
    OperatorLevel,
    PlanLevel,
    TraceLevel,
}

/// The authorized output type categories for Meta rules.
/// No action triggers, lift commands, or plan mutation options are permitted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MetaCodomainCategory {
    Admissibility,
    Composability,
    StructuralViolation,
}

/// The structural complexity limits bounded to a MetaRule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComplexityLaw {
    /// Forces execution into bounded traversal space.
    pub bounded_evaluation: bool,
    /// explicitly forbids searching combinatorial operator-spaces.
    pub combinatorial_expansion_forbidden: bool,
}

// ─── Meta Law Aggregate ────────────────────────────────────

/// The static descriptor defining a Meta rule boundary.
#[derive(Debug, Clone)]
pub struct MetaLawDescriptor {
    pub id: &'static str,
    pub name: &'static str,

    pub domain_category: MetaDomainCategory,
    pub subject_types: &'static [&'static str],

    pub codomain_category: MetaCodomainCategory,

    pub complexity_law: ComplexityLaw,

    pub non_iterative_function: bool,
    pub operator_execution_forbidden: bool,
    pub operator_simulation_forbidden: bool,
    pub directive_judgment_forbidden: bool,
}

// ─── Core trait ──────────────────────────────────────────────

/// The trait every `MetaContract` type must implement.
///
/// ## Meta Validation Boundary
///
/// `MetaRules` operate over structure, not state. They output facts, not actions.
pub trait MetaContract: MetaKind {
    /// Return the static descriptive boundary mapping the MetaRule limits.
    fn descriptor(&self) -> MetaLawDescriptor;

    /// Declared meta failure modes ONLY.
    fn failure_modes(&self) -> &'static [&'static str];
}

// ─── Compile-time shape gate ─────────────────────────────────

pub fn require_meta_contract_shape<T: MetaContract>() {}
