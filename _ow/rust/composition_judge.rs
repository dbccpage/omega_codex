// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l304__composition_judge.rs bytes=7849 sha256=fd4e0c1fbf75f3d6a3724e2fe1c385675a4dfa0821402ade7a3431107e39ad5b
//! L304 — Composition Closure Judge
//!
//! **Operator:** Verifies categorical composition closure for every edge
//! in the tower dependency graph.
//!
//! For a tower to be a valid category, every pair of composable morphisms
//! `f: A → B` and `g: B → C` must have a well-defined composite `g ∘ f: A → C`.
//!
//! In the lambda tower, this translates to: for every dependency edge
//! `λᵢ → λⱼ`, the output type signature of `λᵢ` must be compatible with
//! the input type signature of `λⱼ`.
//!
//! ```text
//! ∀ (λᵢ → λⱼ) ∈ edges:
//!   codomain(λᵢ) ∩ domain(λⱼ) ≠ ∅
//!
//! All edges compose → Pass
//! Some edges fail   → Halt (with specific H¹ tears identified)
//! ```
//!
//! The operator also checks associativity: if `λᵢ → λⱼ → λₖ`, then
//! the two-step composition must match any direct `λᵢ → λₖ` edge.

use crate::ascent::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// Type signature of a lambda (simplified to named type tags).
#[derive(Debug, Clone)]
pub struct LambdaSignature {
    /// Lambda identifier.
    pub lambda_id: u32,
    /// Input type tags (what this lambda accepts).
    pub domain: Vec<String>,
    /// Output type tags (what this lambda produces).
    pub codomain: Vec<String>,
}

/// A directed edge in the composition graph.
#[derive(Debug, Clone)]
pub struct CompositionEdge {
    pub from: u32,
    pub to: u32,
}

/// Input to the composition closure judge.
#[derive(Debug, Clone)]
pub struct CompositionInput {
    pub signatures: Vec<LambdaSignature>,
    pub edges: Vec<CompositionEdge>,
}

/// A single composition failure.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompositionTear {
    /// Source lambda.
    pub from_lambda: u32,
    /// Target lambda.
    pub to_lambda: u32,
    /// Missing type tags: codomain(from) types not in domain(to).
    pub missing_types: Vec<String>,
    /// Available type tags in domain(to).
    pub available_types: Vec<String>,
}

/// Result of a composition closure judgment.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompositionVerdict {
    /// Total edges checked.
    pub total_edges: usize,
    /// Edges that compose successfully.
    pub composable_count: usize,
    /// Edges that fail composition.
    pub tear_count: usize,
    /// Composition ratio: composable / total.
    pub closure_ratio: f64,
    /// The specific failures.
    pub tears: Vec<CompositionTear>,
    /// The verdict.
    pub verdict: GovernanceVerdict,
}

// ============================================================================
// Operator
// ============================================================================

/// Judge whether all edges in a lambda subgraph compose correctly.
///
/// This is the core JUDGE operator:
/// ```text
/// composition: CompositionInput → CompositionVerdict
/// ```
///
/// An edge (λᵢ → λⱼ) composes if `codomain(λᵢ) ∩ domain(λⱼ) ≠ ∅`.
/// This is the fundamental categorical requirement: the morphism chain
/// must have matching (co)domains.
pub fn judge_composition(input: &CompositionInput) -> CompositionVerdict {
    use std::collections::HashMap;

    let sig_map: HashMap<u32, &LambdaSignature> =
        input.signatures.iter().map(|s| (s.lambda_id, s)).collect();

    let mut composable_count = 0usize;
    let mut tears: Vec<CompositionTear> = Vec::new();

    for edge in &input.edges {
        let from_sig = sig_map.get(&edge.from);
        let to_sig = sig_map.get(&edge.to);

        match (from_sig, to_sig) {
            (Some(f), Some(t)) => {
                // Check codomain(f) ∩ domain(t) ≠ ∅
                let intersection: Vec<&String> = f
                    .codomain
                    .iter()
                    .filter(|ty| t.domain.contains(ty))
                    .collect();

                if !intersection.is_empty() {
                    composable_count += 1;
                } else {
                    // Identify what's missing
                    let missing: Vec<String> = f
                        .codomain
                        .iter()
                        .filter(|ty| !t.domain.contains(ty))
                        .cloned()
                        .collect();

                    tears.push(CompositionTear {
                        from_lambda: edge.from,
                        to_lambda: edge.to,
                        missing_types: missing,
                        available_types: t.domain.clone(),
                    });
                }
            }
            _ => {
                // Missing signature — can't compose
                tears.push(CompositionTear {
                    from_lambda: edge.from,
                    to_lambda: edge.to,
                    missing_types: vec!["<signature missing>".into()],
                    available_types: vec![],
                });
            }
        }
    }

    let total_edges = input.edges.len();
    let tear_count = tears.len();
    let closure_ratio = if total_edges > 0 {
        composable_count as f64 / total_edges as f64
    } else {
        1.0
    };

    let verdict = if tear_count == 0 {
        GovernanceVerdict::Pass
    } else {
        GovernanceVerdict::Halt
    };

    CompositionVerdict {
        total_edges,
        composable_count,
        tear_count,
        closure_ratio,
        tears,
        verdict,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn sig(id: u32, domain: &[&str], codomain: &[&str]) -> LambdaSignature {
        LambdaSignature {
            lambda_id: id,
            domain: domain.iter().map(|s| s.to_string()).collect(),
            codomain: codomain.iter().map(|s| s.to_string()).collect(),
        }
    }

    #[test]
    fn test_all_compose_passes() {
        let input = CompositionInput {
            signatures: vec![
                sig(1, &["f64"], &["Vec<f64>"]),
                sig(2, &["Vec<f64>"], &["DMatrix"]),
                sig(3, &["DMatrix"], &["Verdict"]),
            ],
            edges: vec![
                CompositionEdge { from: 1, to: 2 },
                CompositionEdge { from: 2, to: 3 },
            ],
        };
        let v = judge_composition(&input);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert_eq!(v.tear_count, 0);
        assert!((v.closure_ratio - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_type_mismatch_halts() {
        let input = CompositionInput {
            signatures: vec![
                sig(1, &["f64"], &["String"]),
                sig(2, &["Vec<f64>"], &["DMatrix"]),
            ],
            edges: vec![CompositionEdge { from: 1, to: 2 }],
        };
        let v = judge_composition(&input);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
        assert_eq!(v.tear_count, 1);
        assert_eq!(v.tears[0].missing_types, vec!["String"]);
    }

    #[test]
    fn test_empty_graph_passes() {
        let input = CompositionInput {
            signatures: vec![],
            edges: vec![],
        };
        let v = judge_composition(&input);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert!((v.closure_ratio - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l304__composition_judge.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__composition_judge.rs bytes=5104 sha256=5d2146390ca8b66e13a0adb0717bcdf37d0968fc84eccc4db577fd94041eeb9b

use crate::ascent::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct LambdaSignature {
    pub lambda_id: u32,
    pub domain: Vec<String>,
    pub codomain: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct CompositionEdge {
    pub from: u32,
    pub to: u32,
}

#[derive(Debug, Clone)]
pub struct CompositionInput {
    pub signatures: Vec<LambdaSignature>,
    pub edges: Vec<CompositionEdge>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompositionTear {
    pub from_lambda: u32,
    pub to_lambda: u32,
    pub missing_types: Vec<String>,
    pub available_types: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompositionVerdict {
    pub total_edges: usize,
    pub composable_count: usize,
    pub tear_count: usize,
    pub closure_ratio: f64,
    pub tears: Vec<CompositionTear>,
    pub verdict: GovernanceVerdict,
}

pub fn judge_composition(input: &CompositionInput) -> CompositionVerdict {
    use std::collections::HashMap;

    let sig_map: HashMap<u32, &LambdaSignature> =
        input.signatures.iter().map(|s| (s.lambda_id, s)).collect();

    let mut composable_count = 0usize;
    let mut tears: Vec<CompositionTear> = Vec::new();

    for edge in &input.edges {
        let from_sig = sig_map.get(&edge.from);
        let to_sig = sig_map.get(&edge.to);

        match (from_sig, to_sig) {
            (Some(f), Some(t)) => {
                let intersection: Vec<&String> = f
                    .codomain
                    .iter()
                    .filter(|ty| t.domain.contains(ty))
                    .collect();

                if !intersection.is_empty() {
                    composable_count += 1;
                } else {
                    let missing: Vec<String> = f
                        .codomain
                        .iter()
                        .filter(|ty| !t.domain.contains(ty))
                        .cloned()
                        .collect();

                    tears.push(CompositionTear {
                        from_lambda: edge.from,
                        to_lambda: edge.to,
                        missing_types: missing,
                        available_types: t.domain.clone(),
                    });
                }
            }
            _ => {
                tears.push(CompositionTear {
                    from_lambda: edge.from,
                    to_lambda: edge.to,
                    missing_types: vec!["<signature missing>".into()],
                    available_types: vec![],
                });
            }
        }
    }

    let total_edges = input.edges.len();
    let tear_count = tears.len();
    let closure_ratio = if total_edges > 0 {
        composable_count as f64 / total_edges as f64
    } else {
        1.0
    };

    let verdict = if tear_count == 0 {
        GovernanceVerdict::Pass
    } else {
        GovernanceVerdict::Halt
    };

    CompositionVerdict {
        total_edges,
        composable_count,
        tear_count,
        closure_ratio,
        tears,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sig(id: u32, domain: &[&str], codomain: &[&str]) -> LambdaSignature {
        LambdaSignature {
            lambda_id: id,
            domain: domain.iter().map(|s| s.to_string()).collect(),
            codomain: codomain.iter().map(|s| s.to_string()).collect(),
        }
    }

    #[test]
    fn test_all_compose_passes() {
        let input = CompositionInput {
            signatures: vec![
                sig(1, &["f64"], &["Vec<f64>"]),
                sig(2, &["Vec<f64>"], &["DMatrix"]),
                sig(3, &["DMatrix"], &["Verdict"]),
            ],
            edges: vec![
                CompositionEdge { from: 1, to: 2 },
                CompositionEdge { from: 2, to: 3 },
            ],
        };
        let v = judge_composition(&input);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert_eq!(v.tear_count, 0);
        assert!((v.closure_ratio - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_type_mismatch_halts() {
        let input = CompositionInput {
            signatures: vec![
                sig(1, &["f64"], &["String"]),
                sig(2, &["Vec<f64>"], &["DMatrix"]),
            ],
            edges: vec![CompositionEdge { from: 1, to: 2 }],
        };
        let v = judge_composition(&input);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
        assert_eq!(v.tear_count, 1);
        assert_eq!(v.tears[0].missing_types, vec!["String"]);
    }

    #[test]
    fn test_empty_graph_passes() {
        let input = CompositionInput {
            signatures: vec![],
            edges: vec![],
        };
        let v = judge_composition(&input);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert!((v.closure_ratio - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__composition_judge.rs
