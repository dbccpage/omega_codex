//! # Unified Search State
//!
//! Enforces the structural obstruction invariant across all search engines.
//! Every engine (MCTS, Everett, CDCL, SA) must operate on this state definition.

/// The immutable invariant structure required for any search state.
pub trait ObstructionState {
    /// Edge-level obstruction (ℓ¹ residual): Φ̂₁
    fn phi_hat_1(&self) -> f64;

    /// Topological obstruction (H¹ or proxy)
    fn h1(&self) -> f64;

    /// Coboundary closure residual: ||δσ||₁
    fn delta_sigma_l1(&self) -> f64;

    /// Validity (PSD, normalization, etc.)
    fn is_valid(&self) -> bool;
}

/// A structural transformation (operator) within the search space.
pub trait AdmissibleOperator<S: ObstructionState> {
    fn name(&self) -> &'static str;

    /// Apply structural transformation to generate a new candidate state
    fn apply(&self, state: &S) -> S;

    /// Quick boolean check if the operator can be safely evaluated (soft constraint)
    fn is_admissible(&self, state: &S) -> bool;
}

/// Global tracking constants for the search score metric.
pub struct ScoreWeights {
    pub lambda_h1: f64,
    pub lambda_delta: f64,
}

/// The single global scoring metric that all policies must optimize.
pub fn score<S: ObstructionState>(s: &S, w: &ScoreWeights) -> f64 {
    if !s.is_valid() {
        return f64::NEG_INFINITY;
    }

    -s.phi_hat_1() - w.lambda_h1 * s.h1() - w.lambda_delta * s.delta_sigma_l1()
}

/// The unified interface all search algos map to.
pub trait SearchEngine<S, Op>
where
    S: ObstructionState + Clone,
    Op: AdmissibleOperator<S>,
{
    /// Run one epoch of exploration and return the best state
    fn step(&mut self, state: &S, ops: &[Op]) -> S;

    /// Execute a standard bounded SBE loop
    fn run(&mut self, initial: S, ops: &[Op], max_steps: usize) -> S {
        let mut current = initial;

        for _ in 0..max_steps {
            let next = self.step(&current, ops);

            // Invariant: Φ̂₁ must not strictly increase.
            // Using a tolerance to allow flat plateaus.
            if next.phi_hat_1() > current.phi_hat_1() + 1e-9 {
                break;
            }

            current = next;

            // Terminal condition
            if current.delta_sigma_l1() == 0.0 {
                break;
            }
        }

        current
    }
}

/// Standard SBE execution wrapper
pub fn sbe_loop<S, Op, E>(engine: &mut E, initial: S, ops: &[Op]) -> S
where
    S: ObstructionState + Clone,
    Op: AdmissibleOperator<S>,
    E: SearchEngine<S, Op>,
{
    engine.run(initial, ops, 128)
}
