//! L1 Projector Solver
//! Solves: min ‖ω‖₁ s.t. dδω = φ

use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge_primal_dual as solve_l1_hodge;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::hodge_structs::L1HodgeCoreOutput as HodgeL1Result;

pub struct L1Projector {
    pub max_iterations: usize,
    pub tolerance: f64,
}

impl L1Projector {
    pub fn new(max_iterations: usize, tolerance: f64) -> Self {
        Self {
            max_iterations,
            tolerance,
        }
    }

    /// Computes the ADMM L1 descent mapping completely statelessly.
    /// Does not evaluate heuristics, only computes the geometric tensor field.
    pub fn project(
        &self,
        graph: &FinitePosetGraph,
        initial_tau: &[f64],
    ) -> Result<HodgeL1Result, String> {
        solve_l1_hodge(graph, initial_tau, 1000, 1e-6)
            .map_err(|e| format!("L1 Projection Failed: {:?}", e))
    }
}
