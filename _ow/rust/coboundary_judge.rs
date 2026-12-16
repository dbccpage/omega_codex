// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l302__coboundary_judge.rs bytes=7341 sha256=0db3747da97a8d13ca7bf5173a1570df4f9eef3072890ea107795a413d49b382
//! L302 — Coboundary Norm Judge
//!
//! **Operator:** ℓ¹ coboundary norm of a section over a lambda subgraph.
//!
//! If λ₁, λ₂, … form a connected subgraph in the dependency graph,
//! assign each lambda a "section value" (e.g., its tier, or its
//! invariance level). The coboundary δσ measures how much these values
//! disagree across edges.
//!
//! ```text
//! ||δσ||₁ = Σ_{(i,j) ∈ edges} |σ(i) - σ(j)|
//!
//! ||δσ||₁ = 0   → Pass   (global section exists, no H¹ obstruction)
//! ||δσ||₁ ≤ ε   → Warn   (small gluing defect)
//! ||δσ||₁ > ε   → Halt   (significant H¹ tear)
//! ```
//!
//! This directly detects the "failure of local pieces to glue globally"
//! that defines an H¹ tear in the tower.

use crate::ascent::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// A node in the lambda dependency subgraph with a section value.
#[derive(Debug, Clone)]
pub struct SectionNode {
    /// Lambda identifier.
    pub lambda_id: u32,
    /// The section value: a real number assigned to this node.
    /// Typically the tier, invariance level, or status code.
    pub sigma: f64,
}

/// An edge in the lambda dependency subgraph.
#[derive(Debug, Clone)]
pub struct SectionEdge {
    /// Source lambda ID.
    pub from: u32,
    /// Target lambda ID.
    pub to: u32,
}

/// Input to the coboundary judge: a section over a subgraph.
#[derive(Debug, Clone)]
pub struct TowerSection {
    /// Nodes with their section values.
    pub nodes: Vec<SectionNode>,
    /// Directed edges (dependency relationships).
    pub edges: Vec<SectionEdge>,
}

/// Result of a coboundary norm judgment.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoboundaryVerdict {
    /// The ℓ¹ norm of the coboundary: ||δσ||₁.
    pub coboundary_norm: f64,
    /// Normalized norm: ||δσ||₁ / |edges|. Measures severity per edge.
    pub normalized_norm: f64,
    /// Number of edges with non-zero coboundary (gluing defects).
    pub defect_count: usize,
    /// Total edges evaluated.
    pub total_edges: usize,
    /// The verdict.
    pub verdict: GovernanceVerdict,
    /// Edges with the largest coboundary contributions.
    pub worst_tears: Vec<(u32, u32, f64)>,
}

// ============================================================================
// Operator
// ============================================================================

/// Compute the ℓ¹ coboundary norm of a tower section.
///
/// This is the core JUDGE operator:
/// ```text
/// coboundary: TowerSection → CoboundaryVerdict
/// ```
///
/// The coboundary operator δ maps 0-cochains (node values) to 1-cochains
/// (edge values): (δσ)(i→j) = σ(j) - σ(i).
///
/// The ℓ¹ norm ||δσ||₁ = Σ |σ(j) - σ(i)| measures total gluing failure.
pub fn judge_coboundary(section: &TowerSection, epsilon: f64) -> CoboundaryVerdict {
    use std::collections::HashMap;

    let sigma_map: HashMap<u32, f64> = section
        .nodes
        .iter()
        .map(|n| (n.lambda_id, n.sigma))
        .collect();

    let mut total_norm = 0.0;
    let mut defect_count = 0usize;
    let mut worst_tears: Vec<(u32, u32, f64)> = Vec::new();

    for edge in &section.edges {
        let s_from = sigma_map.get(&edge.from).copied().unwrap_or(0.0);
        let s_to = sigma_map.get(&edge.to).copied().unwrap_or(0.0);

        let coboundary = (s_to - s_from).abs();
        total_norm += coboundary;

        if coboundary > 1e-12 {
            defect_count += 1;
            worst_tears.push((edge.from, edge.to, coboundary));
        }
    }

    let total_edges = section.edges.len();
    let normalized = if total_edges > 0 {
        total_norm / total_edges as f64
    } else {
        0.0
    };

    // Sort tears by magnitude (descending), keep top 5.
    worst_tears.sort_by(|a, b| b.2.partial_cmp(&a.2).unwrap_or(std::cmp::Ordering::Equal));
    worst_tears.truncate(5);

    let verdict = if total_norm < 1e-12 {
        GovernanceVerdict::Pass
    } else if total_norm <= epsilon {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CoboundaryVerdict {
        coboundary_norm: total_norm,
        normalized_norm: normalized,
        defect_count,
        total_edges,
        verdict,
        worst_tears,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_global_section_passes() {
        // All nodes at the same tier → δσ = 0
        let section = TowerSection {
            nodes: vec![
                SectionNode {
                    lambda_id: 1,
                    sigma: 3.0,
                },
                SectionNode {
                    lambda_id: 2,
                    sigma: 3.0,
                },
                SectionNode {
                    lambda_id: 3,
                    sigma: 3.0,
                },
            ],
            edges: vec![
                SectionEdge { from: 1, to: 2 },
                SectionEdge { from: 2, to: 3 },
            ],
        };
        let v = judge_coboundary(&section, 1.0);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert!(v.coboundary_norm < 1e-12);
        assert_eq!(v.defect_count, 0);
    }

    #[test]
    fn test_h1_tear_detected() {
        // Nodes at different tiers → large coboundary
        let section = TowerSection {
            nodes: vec![
                SectionNode {
                    lambda_id: 1,
                    sigma: 1.0,
                },
                SectionNode {
                    lambda_id: 2,
                    sigma: 8.0,
                },
                SectionNode {
                    lambda_id: 3,
                    sigma: 15.0,
                },
            ],
            edges: vec![
                SectionEdge { from: 1, to: 2 },
                SectionEdge { from: 2, to: 3 },
            ],
        };
        let v = judge_coboundary(&section, 5.0);
        // ||δσ||₁ = |8-1| + |15-8| = 7 + 7 = 14
        assert!((v.coboundary_norm - 14.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
        assert_eq!(v.defect_count, 2);
    }

    #[test]
    fn test_small_defect_warns() {
        let section = TowerSection {
            nodes: vec![
                SectionNode {
                    lambda_id: 1,
                    sigma: 3.0,
                },
                SectionNode {
                    lambda_id: 2,
                    sigma: 3.5,
                },
            ],
            edges: vec![SectionEdge { from: 1, to: 2 }],
        };
        let v = judge_coboundary(&section, 1.0);
        assert!((v.coboundary_norm - 0.5).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Warn);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l302__coboundary_judge.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__coboundary_judge.rs bytes=4582 sha256=baa22da1c7c380504e401f806ee21c8bb01c58458b324aacc5e2f60133777089

use crate::ascent::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct SectionNode {
    pub lambda_id: u32,
    pub sigma: f64,
}

#[derive(Debug, Clone)]
pub struct SectionEdge {
    pub from: u32,
    pub to: u32,
}

#[derive(Debug, Clone)]
pub struct TowerSection {
    pub nodes: Vec<SectionNode>,
    pub edges: Vec<SectionEdge>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoboundaryVerdict {
    pub coboundary_norm: f64,
    pub normalized_norm: f64,
    pub defect_count: usize,
    pub total_edges: usize,
    pub verdict: GovernanceVerdict,
    pub worst_tears: Vec<(u32, u32, f64)>,
}

pub fn judge_coboundary(section: &TowerSection, epsilon: f64) -> CoboundaryVerdict {
    use std::collections::HashMap;

    let sigma_map: HashMap<u32, f64> = section
        .nodes
        .iter()
        .map(|n| (n.lambda_id, n.sigma))
        .collect();

    let mut total_norm = 0.0;
    let mut defect_count = 0usize;
    let mut worst_tears: Vec<(u32, u32, f64)> = Vec::new();

    for edge in &section.edges {
        let s_from = sigma_map.get(&edge.from).copied().unwrap_or(0.0);
        let s_to = sigma_map.get(&edge.to).copied().unwrap_or(0.0);

        let coboundary = (s_to - s_from).abs();
        total_norm += coboundary;

        if coboundary > 1e-12 {
            defect_count += 1;
            worst_tears.push((edge.from, edge.to, coboundary));
        }
    }

    let total_edges = section.edges.len();
    let normalized = if total_edges > 0 {
        total_norm / total_edges as f64
    } else {
        0.0
    };

    worst_tears.sort_by(|a, b| b.2.partial_cmp(&a.2).unwrap_or(std::cmp::Ordering::Equal));
    worst_tears.truncate(5);

    let verdict = if total_norm < 1e-12 {
        GovernanceVerdict::Pass
    } else if total_norm <= epsilon {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CoboundaryVerdict {
        coboundary_norm: total_norm,
        normalized_norm: normalized,
        defect_count,
        total_edges,
        verdict,
        worst_tears,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_global_section_passes() {
        let section = TowerSection {
            nodes: vec![
                SectionNode {
                    lambda_id: 1,
                    sigma: 3.0,
                },
                SectionNode {
                    lambda_id: 2,
                    sigma: 3.0,
                },
                SectionNode {
                    lambda_id: 3,
                    sigma: 3.0,
                },
            ],
            edges: vec![
                SectionEdge { from: 1, to: 2 },
                SectionEdge { from: 2, to: 3 },
            ],
        };
        let v = judge_coboundary(&section, 1.0);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert!(v.coboundary_norm < 1e-12);
        assert_eq!(v.defect_count, 0);
    }

    #[test]
    fn test_h1_tear_detected() {
        let section = TowerSection {
            nodes: vec![
                SectionNode {
                    lambda_id: 1,
                    sigma: 1.0,
                },
                SectionNode {
                    lambda_id: 2,
                    sigma: 8.0,
                },
                SectionNode {
                    lambda_id: 3,
                    sigma: 15.0,
                },
            ],
            edges: vec![
                SectionEdge { from: 1, to: 2 },
                SectionEdge { from: 2, to: 3 },
            ],
        };
        let v = judge_coboundary(&section, 5.0);
        assert!((v.coboundary_norm - 14.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
        assert_eq!(v.defect_count, 2);
    }

    #[test]
    fn test_small_defect_warns() {
        let section = TowerSection {
            nodes: vec![
                SectionNode {
                    lambda_id: 1,
                    sigma: 3.0,
                },
                SectionNode {
                    lambda_id: 2,
                    sigma: 3.5,
                },
            ],
            edges: vec![SectionEdge { from: 1, to: 2 }],
        };
        let v = judge_coboundary(&section, 1.0);
        assert!((v.coboundary_norm - 0.5).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Warn);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__coboundary_judge.rs
