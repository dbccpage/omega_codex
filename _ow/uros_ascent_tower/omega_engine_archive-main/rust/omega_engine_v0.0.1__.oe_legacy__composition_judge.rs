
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
