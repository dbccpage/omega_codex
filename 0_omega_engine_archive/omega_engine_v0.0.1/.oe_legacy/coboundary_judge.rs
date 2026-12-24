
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
