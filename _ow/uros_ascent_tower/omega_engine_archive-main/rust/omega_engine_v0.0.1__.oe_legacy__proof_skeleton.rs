
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InferenceRule {
    pub name: String,
    pub arity: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ProofNode {
    Hypothesis { label: String },
    Inference {
        rule: String,
        premises: Vec<ProofNode>,
        conclusion: String,
    },
    Hole { goal: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofSkeleton {
    pub root: ProofNode,
    pub holes: usize,
    pub depth: usize,
}

pub fn generate_skeleton(
    hypotheses: &[String],
    goal: &str,
    rules: &[InferenceRule],
    max_depth: usize,
) -> ProofSkeleton {
    let root = backward_chain(hypotheses, goal, rules, 0, max_depth);
    let holes = count_holes(&root);
    let depth = tree_depth(&root);
    ProofSkeleton { root, holes, depth }
}

fn backward_chain(
    hypotheses: &[String],
    goal: &str,
    rules: &[InferenceRule],
    depth: usize,
    max_depth: usize,
) -> ProofNode {
    if hypotheses.iter().any(|h| h == goal) {
        return ProofNode::Hypothesis {
            label: goal.to_string(),
        };
    }

    if depth >= max_depth {
        return ProofNode::Hole {
            goal: goal.to_string(),
        };
    }

    if let Some(rule) = rules.first() {
        let premises: Vec<ProofNode> = (0..rule.arity)
            .map(|i| {
                let sub_goal = format!("{}_{}", goal, i);
                backward_chain(hypotheses, &sub_goal, &rules[1..], depth + 1, max_depth)
            })
            .collect();

        ProofNode::Inference {
            rule: rule.name.clone(),
            premises,
            conclusion: goal.to_string(),
        }
    } else {
        ProofNode::Hole {
            goal: goal.to_string(),
        }
    }
}

fn count_holes(node: &ProofNode) -> usize {
    match node {
        ProofNode::Hole { .. } => 1,
        ProofNode::Hypothesis { .. } => 0,
        ProofNode::Inference { premises, .. } => premises.iter().map(count_holes).sum(),
    }
}

fn tree_depth(node: &ProofNode) -> usize {
    match node {
        ProofNode::Hole { .. } | ProofNode::Hypothesis { .. } => 0,
        ProofNode::Inference { premises, .. } => {
            1 + premises.iter().map(tree_depth).max().unwrap_or(0)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hypothesis_direct_match() {
        let skel = generate_skeleton(&["P".into()], "P", &[], 5);
        assert_eq!(skel.holes, 0);
        assert!(matches!(skel.root, ProofNode::Hypothesis { .. }));
    }

    #[test]
    fn test_no_rules_produces_hole() {
        let skel = generate_skeleton(&["P".into()], "Q", &[], 5);
        assert_eq!(skel.holes, 1);
        assert!(matches!(skel.root, ProofNode::Hole { .. }));
    }

    #[test]
    fn test_inference_produces_subgoals() {
        let rules = vec![InferenceRule {
            name: "→-elim".into(),
            arity: 2,
        }];
        let skel = generate_skeleton(&[], "Q", &rules, 2);
        assert!(skel.depth >= 1);
    }
}
