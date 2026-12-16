// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l111__proof_skeleton.rs bytes=4242 sha256=c64f71c71f28fa47b2066e121cfbf0fcb2c81e8f337b2c986f1a0fd9445a453e
//! L111 — Formal Proof Skeleton Generator
//!
//! **Operator:** Generates a natural deduction proof tree frame from
//! a conjecture and a set of available inference rules.
//!
//! This is a GENERATE morphism: given hypotheses H and goal G,
//! it produces a proof tree skeleton `Γ ⊢ G` with holes for lemmas.
//!
//! ```text
//! generate: (Hypotheses, Goal) → ProofSkeleton
//! ```

use serde::{Deserialize, Serialize};

/// An inference rule in natural deduction.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InferenceRule {
    pub name: String,
    /// Number of premises this rule requires.
    pub arity: usize,
}

/// A node in a proof skeleton.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ProofNode {
    /// A hypothesis (axiom/assumption).
    Hypothesis { label: String },
    /// An inference step applying a rule to sub-proofs.
    Inference {
        rule: String,
        premises: Vec<ProofNode>,
        conclusion: String,
    },
    /// A hole (lemma needed).
    Hole { goal: String },
}

/// A proof skeleton: a tree with holes.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofSkeleton {
    pub root: ProofNode,
    /// Number of holes remaining.
    pub holes: usize,
    /// Depth of the tree.
    pub depth: usize,
}

/// Generate a proof skeleton by backward chaining from the goal.
///
/// Starting from the goal, try to match inference rules and produce
/// sub-goals. If no rule applies, leave a hole.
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
    // Direct match: goal is a hypothesis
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

    // Try first applicable rule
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l111__proof_skeleton.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__proof_skeleton.rs bytes=3207 sha256=15b463d021ce454871cdf7baf284365f43b18475f1ea26db783e497254e0fd46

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__proof_skeleton.rs
