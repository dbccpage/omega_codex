//! `extensive_form_game` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_21fe9d83;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_21fe9d83<T> = std::result::Result<T, BoundaryError_21fe9d83>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `extensive_form_game` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ExtensiveFormGame {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ExtensiveFormGame {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Origin: omega_engine/crates_rs/omega_economics/src/extensive_form_game.rs
// Claim: urn:omega:crates_rs:omega-economics:extensive-form-game:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ExtensiveFormGame::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ExtensiveFormGame::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Finite perfect-information zero-sum tree. Empty children make a terminal payoff.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackwardInductionValue {
    nodes: usize,
    root: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ZeroSumNode {
    pub children: Vec<usize>,
    pub payoff: i64,
    pub maximizer: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GameTreeError {
    Empty,
    Bound,
    Child,
    Cycle,
}

impl std::fmt::Display for GameTreeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Empty => write!(f, "game tree needs a root"),
            Self::Bound => write!(f, "game tree exceeds 32 nodes"),
            Self::Child => write!(f, "child index is outside the tree"),
            Self::Cycle => write!(f, "game tree contains a cycle"),
        }
    }
}

impl std::error::Error for GameTreeError {}

impl BackwardInductionValue {
    pub fn evaluate(nodes: &[ZeroSumNode]) -> Result<Self, GameTreeError> {
        if nodes.is_empty() {
            return Err(GameTreeError::Empty);
        }
        if nodes.len() > 32 {
            return Err(GameTreeError::Bound);
        }
        let mut color = vec![0u8; nodes.len()];
        let mut cache = vec![None; nodes.len()];
        let root = eval_node(0, nodes, &mut color, &mut cache)?;
        Ok(Self {
            nodes: nodes.len(),
            root,
        })
    }

    pub fn root_value(&self) -> i64 {
        self.root
    }

    pub fn nodes(&self) -> usize {
        self.nodes
    }
}

fn combine_child_value(acc: Option<i64>, child_value: i64, maximizer: bool) -> i64 {
    match acc {
        None => child_value,
        Some(best) if maximizer => best.max(child_value),
        Some(best) => best.min(child_value),
    }
}

fn eval_children(
    node: &ZeroSumNode,
    nodes: &[ZeroSumNode],
    color: &mut [u8],
    cache: &mut [Option<i64>],
) -> Result<i64, GameTreeError> {
    let mut acc: Option<i64> = None;
    for &child in &node.children {
        if child >= nodes.len() {
            return Err(GameTreeError::Child);
        }
        let child_value = eval_node(child, nodes, color, cache)?;
        acc = Some(combine_child_value(acc, child_value, node.maximizer));
    }
    acc.ok_or(GameTreeError::Empty)
}

fn eval_node(
    index: usize,
    nodes: &[ZeroSumNode],
    color: &mut [u8],
    cache: &mut [Option<i64>],
) -> Result<i64, GameTreeError> {
    match color.get(index).copied() {
        Some(2) => return cache.get(index).copied().flatten().ok_or(GameTreeError::Cycle),
        Some(1) => return Err(GameTreeError::Cycle),
        None => return Err(GameTreeError::Child),
        Some(_) => {}
    }
    color[index] = 1;
    let node = &nodes[index];
    let value = if node.children.is_empty() {
        node.payoff
    } else {
        eval_children(node, nodes, color, cache)?
    };
    color[index] = 2;
    cache[index] = Some(value);
    Ok(value)
}

#[cfg(test)]
mod exact_game_tree_tests {
    use super::*;

    #[test]
    fn maximizer_picks_the_larger_terminal() {
        let nodes = vec![
            ZeroSumNode { children: vec![1, 2], payoff: 0, maximizer: true },
            ZeroSumNode { children: vec![], payoff: 1, maximizer: false },
            ZeroSumNode { children: vec![], payoff: 4, maximizer: false },
        ];
        let value = BackwardInductionValue::evaluate(&nodes).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(value.root_value(), 4);
        assert_eq!(value.nodes(), 3);
    }

    #[test]
    fn a_cycle_is_refused() {
        let nodes = vec![ZeroSumNode { children: vec![0], payoff: 0, maximizer: true }];
        assert_eq!(
            BackwardInductionValue::evaluate(&nodes),
            Err(GameTreeError::Cycle)
        );
    }
}
