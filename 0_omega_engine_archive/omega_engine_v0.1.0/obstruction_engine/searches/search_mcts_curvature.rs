use std::collections::HashMap;

/// Configuration for curvature-guided MCTS.
#[derive(Debug, Clone)]
pub struct CurvatureMctsConfig {
    pub exploration_weight: f64,
    pub curvature_weight: f64,
    pub max_depth: usize,
}

impl Default for CurvatureMctsConfig {
    fn default() -> Self {
        Self {
            exploration_weight: 1.0,
            curvature_weight: 0.5,
            max_depth: 10,
        }
    }
}

/// A node in the curvature-guided MCTS tree.
///
/// Following the Propose/Judge/Prove isolation contract:
/// - Search proposes (allocates node, manages tree edges).
/// - Engine computes value and curvature via external Evaluator/Solver and injects them here.
#[derive(Debug, Clone)]
pub struct CurvatureMctsNode<S> {
    pub id: String,
    pub state: S,
    pub value: f64,
    pub curvature: f64,
    pub visits: u32,
    pub children: Vec<String>,
    pub parent_id: Option<String>,
    pub depth: usize,
    pub is_expanded: bool,
}

impl<S> CurvatureMctsNode<S> {
    pub fn new(
        id: String,
        state: S,
        value: f64,
        curvature: f64,
        parent_id: Option<String>,
        depth: usize,
    ) -> Self {
        Self {
            id,
            state,
            value,
            curvature,
            visits: 0,
            children: Vec::new(),
            parent_id,
            depth,
            is_expanded: false,
        }
    }

    /// UCB1 algorithm modified to include a geometric curvature bonus.
    pub fn ucb1_with_curvature(&self, config: &CurvatureMctsConfig, root_visits: u32) -> f64 {
        if self.visits == 0 {
            return f64::INFINITY;
        }

        let exploitation = self.value;
        let exploration_term =
            ((root_visits as f64 + 1.0).ln() / (self.visits as f64 + 1.0)).sqrt();
        let curvature_bonus = config.curvature_weight * self.curvature;

        exploitation + config.exploration_weight * exploration_term + curvature_bonus
    }
}

/// Curvature-Guided MCTS Search Unit.
///
/// Strictly maintains the tree structure and scheduling policy.
/// It MUST NOT compute curvature or heuristics itself.
pub struct CurvatureMctsSearch<S> {
    pub nodes: HashMap<String, CurvatureMctsNode<S>>,
    pub root_id: String,
    pub config: CurvatureMctsConfig,
    node_counter: usize,
}

impl<S: Clone> CurvatureMctsSearch<S> {
    pub fn new(
        seed_state: S,
        initial_value: f64,
        initial_curvature: f64,
        config: CurvatureMctsConfig,
    ) -> Self {
        let mut nodes = HashMap::new();
        let root_id = "root".to_string();

        nodes.insert(
            root_id.clone(),
            CurvatureMctsNode::new(
                root_id.clone(),
                seed_state,
                initial_value,
                initial_curvature,
                None,
                0,
            ),
        );

        Self {
            nodes,
            root_id,
            config,
            node_counter: 1,
        }
    }

    fn mint_id(&mut self) -> String {
        let id = format!("node_{}", self.node_counter);
        self.node_counter += 1;
        id
    }

    /// Selects the best leaf node using Curvature-UCB1 policy.
    pub fn select(&self) -> String {
        let mut current_id = self.root_id.clone();

        loop {
            let node = self.nodes.get(&current_id).expect("Node must exist");

            if !node.is_expanded || node.children.is_empty() || node.depth >= self.config.max_depth
            {
                return current_id;
            }

            let root_visits = self.nodes.get(&self.root_id).map(|n| n.visits).unwrap_or(0);

            let mut best_score = f64::NEG_INFINITY;
            let mut best_child = None;

            for child_id in &node.children {
                if let Some(child) = self.nodes.get(child_id) {
                    let score = child.ucb1_with_curvature(&self.config, root_visits);
                    if score > best_score {
                        best_score = score;
                        best_child = Some(child_id.clone());
                    }
                }
            }

            if let Some(best) = best_child {
                current_id = best;
            } else {
                return current_id;
            }
        }
    }

    /// Expands the node with the provided children states and their pre-computed metrics.
    /// The Engine is responsible for generating children and evaluating them.
    pub fn expand(&mut self, parent_id: &str, children_evals: Vec<(S, f64, f64)>) -> Vec<String> {
        let parent_depth = {
            let parent = self.nodes.get(parent_id).expect("Parent must exist");
            parent.depth
        };

        if parent_depth >= self.config.max_depth {
            return vec![];
        }

        let mut child_ids = Vec::with_capacity(children_evals.len());

        for (state, value, curvature) in children_evals {
            let child_id = self.mint_id();
            let child_node = CurvatureMctsNode::new(
                child_id.clone(),
                state,
                value,
                curvature,
                Some(parent_id.to_string()),
                parent_depth + 1,
            );

            self.nodes.insert(child_id.clone(), child_node);
            child_ids.push(child_id);
        }

        let parent = self.nodes.get_mut(parent_id).expect("Parent must exist");
        parent.children.extend(child_ids.clone());
        parent.is_expanded = true;

        child_ids
    }

    /// Backpropagates the reward value up the tree.
    pub fn backpropagate(&mut self, start_id: &str, reward: f64) {
        let mut current_opt = Some(start_id.to_string());

        while let Some(current_id) = current_opt {
            if let Some(node) = self.nodes.get_mut(&current_id) {
                node.visits += 1;
                // Incremental average update
                node.value =
                    (node.value * (node.visits as f64 - 1.0) + reward) / node.visits as f64;
                current_opt = node.parent_id.clone();
            } else {
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ucb1_curvature_policy() {
        let config = CurvatureMctsConfig {
            exploration_weight: 1.0,
            curvature_weight: 0.5,
            max_depth: 5,
        };

        let mut search = CurvatureMctsSearch::new("root_state", 0.0, 0.0, config);
        
        let children = vec![
            ("child_1", 0.5, 0.1), // low value, low curv
            ("child_2", 0.5, 2.0), // low value, high curv
            ("child_3", 0.9, 0.1), // high value, low curv
        ];
        
        let child_ids = search.expand("root", children);
        assert_eq!(child_ids.len(), 3);
        
        // Root has 0 visits, so UCB1 is infinity for all. select() will just pick first encountered or break out
        let selected = search.select();
        // The children have 0 visits. Their UCB is infinity.
        assert!(child_ids.contains(&selected));

        // Let's manually set visits to see the scoring effect
        search.nodes.get_mut(&child_ids[0]).unwrap().visits = 1;
        search.nodes.get_mut(&child_ids[1]).unwrap().visits = 1;
        search.nodes.get_mut(&child_ids[2]).unwrap().visits = 1;
        search.nodes.get_mut("root").unwrap().visits = 3;

        let selected2 = search.select();
        // child_2 has high curvature, child_3 has high value.
        // C1: 0.5 + 1.0*sqrt(ln(4)/2) + 0.5*0.1 = 0.5 + 0.832 + 0.05 = 1.382
        // C2: 0.5 + 1.0*sqrt(ln(4)/2) + 0.5*2.0 = 0.5 + 0.832 + 1.0  = 2.332
        // C3: 0.9 + 1.0*sqrt(ln(4)/2) + 0.5*0.1 = 0.9 + 0.832 + 0.05 = 1.782
        
        // Best should be child_2 because of the high curvature bonus.
        assert_eq!(selected2, child_ids[1]);
    }
}
