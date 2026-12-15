use crate::obstruction_engine::searches::search_mcts_curvature::{
    CurvatureMctsConfig, CurvatureMctsSearch,
};

/// Evaluates a state and returns (Value, Curvature).
///
/// Under the strict Propose/Judge/Prove contract, this Trait abstracts the
/// Solver/Functional layer away from the Engine orchestration loop.
pub trait CurvatureEvaluator<S> {
    /// Returns `(value, curvature)` where higher curvature indicates a
    /// structural bifurcation or decision boundary (fragility).
    fn evaluate(&self, state: &S) -> (f64, f64);
}

/// Proposes transitions/actions from a given state.
///
/// Maps to the Generator/Operator layer in the architecture.
pub trait ProposalGenerator<S> {
    fn generate_children(&self, state: &S) -> Vec<S>;
}

/// Orchestrates the Curvature-Guided Monte Carlo Tree Search.
///
/// This Engine wires together:
/// - A Search Unit (`CurvatureMctsSearch`) for maintaining the tree & UCB1 policy.
/// - An Evaluator/Solver bridge (`CurvatureEvaluator`) for extracting $\Gamma_2$ or Latent Curvature.
/// - A Generator (`ProposalGenerator`) for proposing new states.
pub struct CurvatureMctsEngine<S, E, G>
where
    S: Clone,
    E: CurvatureEvaluator<S>,
    G: ProposalGenerator<S>,
{
    pub search: CurvatureMctsSearch<S>,
    pub evaluator: E,
    pub generator: G,
}

impl<S: Clone, E: CurvatureEvaluator<S>, G: ProposalGenerator<S>> CurvatureMctsEngine<S, E, G> {
    pub fn new(
        seed_state: S,
        evaluator: E,
        generator: G,
        config: CurvatureMctsConfig,
    ) -> Self {
        // Initial evaluation (Proving)
        let (initial_value, initial_curvature) = evaluator.evaluate(&seed_state);
        
        // Initialize search (Proposing)
        let search = CurvatureMctsSearch::new(
            seed_state,
            initial_value,
            initial_curvature,
            config,
        );

        Self {
            search,
            evaluator,
            generator,
        }
    }

    /// Performs one MCTS iteration: Select -> Propose -> Evaluate -> Backpropagate.
    pub fn step(&mut self) -> String {
        // 1. Select
        let leaf_id = self.search.select();

        // 2. Propose
        let leaf_state = self.search.nodes.get(&leaf_id).unwrap().state.clone();
        let children = self.generator.generate_children(&leaf_state);

        if children.is_empty() {
            // Cannot expand, backpropagate existing value to avoid dead-ends stalling the tree
            let leaf_val = self.search.nodes.get(&leaf_id).unwrap().value;
            self.search.backpropagate(&leaf_id, leaf_val);
            return leaf_id;
        }

        // 3. Evaluate new children (Prove/Judge via Boundary)
        let mut child_evals = Vec::with_capacity(children.len());
        for child_state in children {
            let (value, curvature) = self.evaluator.evaluate(&child_state);
            child_evals.push((child_state, value, curvature));
        }

        // 4. Expand Search Tree
        let child_ids = self.search.expand(&leaf_id, child_evals);

        // 5. Backpropagate
        // For standard MCTS, one would do a deep rollout here. 
        // Since curvature evaluation is expensive and guides the search, 
        // we use a 1-step lookahead proxy (the evaluated value) and backpropagate it.
        for child_id in &child_ids {
            let val = self.search.nodes.get(child_id).unwrap().value;
            self.search.backpropagate(child_id, val);
        }

        leaf_id
    }

    /// Run the engine for a fixed number of iterations.
    pub fn run(&mut self, iterations: usize) {
        for _ in 0..iterations {
            self.step();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone)]
    struct MockState(i32);

    struct MockEvaluator;
    impl CurvatureEvaluator<MockState> for MockEvaluator {
        fn evaluate(&self, state: &MockState) -> (f64, f64) {
            // value = state value, curvature = 0.5 * value
            (state.0 as f64, (state.0 as f64) * 0.5)
        }
    }

    struct MockGenerator;
    impl ProposalGenerator<MockState> for MockGenerator {
        fn generate_children(&self, state: &MockState) -> Vec<MockState> {
            if state.0 >= 3 {
                vec![]
            } else {
                vec![MockState(state.0 + 1), MockState(state.0 + 2)]
            }
        }
    }

    #[test]
    fn test_engine_orchestration() {
        let config = CurvatureMctsConfig {
            exploration_weight: 1.0,
            curvature_weight: 0.5,
            max_depth: 5,
        };

        let evaluator = MockEvaluator;
        let generator = MockGenerator;
        let mut engine = CurvatureMctsEngine::new(MockState(0), evaluator, generator, config);

        assert_eq!(engine.search.nodes.len(), 1); // Only root

        engine.step();
        
        // Root generated MockState(1) and MockState(2). Total nodes = 3.
        assert_eq!(engine.search.nodes.len(), 3);

        // Run a few more steps
        engine.run(5);
        
        assert!(engine.search.nodes.len() > 3);
        
        // Ensure root visits incremented
        assert!(engine.search.nodes.get("root").unwrap().visits >= 6);
    }
}
