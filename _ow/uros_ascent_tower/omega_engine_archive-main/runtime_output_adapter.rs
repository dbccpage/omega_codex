use crate::obstruction_engine::runtime::runtime_policies::RuntimePolicies;
use crate::obstruction_engine::runtime::runtime_state::RuntimeState;
use crate::obstruction_engine::types::runtime_types::Solution;

pub fn project_best_solution(state: &RuntimeState, policies: &RuntimePolicies) -> Solution {
    Solution {
        success: state.phi < policies.phi_threshold,
        expr: state.best_expr.clone(),
    }
}
