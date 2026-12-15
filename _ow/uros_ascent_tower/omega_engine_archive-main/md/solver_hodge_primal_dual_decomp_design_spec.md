> **ARCHITECTURAL BOUNDARY UPDATE:** This solver is strictly an L2 Heuristic Proposer. It MUST NOT act as an L5 Certifier.
> 
# `solver_hodge_primal_dual_decomp.rs` – Pure Fixpoint L₁‑Hodge Decomposition

**Phase:** Phase 3
**Status:** Approved for Implementation
**Subject:** Categorical Lift of the $L_1$-Hodge Decomposition
**Classification:** Architectural Design Specification

---

## Axiomatic Preamble: The Rejection of Procedural State

In the Omega Engine, mutable state updated within a procedural iteration block (e.g., `while error > tol { mutate(x) }`) is fundamentally **BANNED**. A `for` loop is a temporal construct that assumes time as a computational primitive. The Omega Engine treats time strictly as an emergent sequence of immutable, localized topological transitions. 

The previous formulation of the Primal-Dual Hybrid Gradient (PDHG) / Chambolle-Pock iteration violated this axiom by holding mutable buffers and stepping them through a loop. We hereby explicitly reject this formulation. 

The $L_1$-Hodge decomposition—the extraction of the exact and irreducible homological components of the $\ell^1$-deficit—must be formalized algebraically. The solver must be defined as a **pure algebraic fixpoint operator**, mapped over an immutable state space, and executed strictly via a recursive functional boundary (`fixpoint_bounded_recursion`).

---

## 1. Base Types (The Primal‑Dual State)

The PDHG iteration is expressed as an **immutable state** that holds the primal variable $f$, the primal over‑relaxation $\bar{f}$, and the dual variable $p$. All three are vectors indexed by edges (1‑simplices). 

```rust
use crate::topology::GraphState;
use crate::math::Vector;
use crate::error::StateError;
use std::sync::Arc;

/// The immutable state object representing a single point in the 
/// Primal-Dual configuration space of the L1-Hodge decomposition.
#[derive(Clone, Debug)]
pub struct L1HodgeState {
    /// The immutable reference to the underlying topological vacuum.
    pub graph: Arc<GraphState>,
    
    /// The primal variable `f`. Represents the 0-form potential.
    pub primal: Vector,
    
    /// The over-relaxed primal variable `\bar{f}`.
    /// \bar{f}_{k} = f_{k} + \theta (f_{k} - f_{k-1})
    pub primal_bar: Vector,
    
    /// The dual variable `p`. Represents the 1-form flow (edge vector).
    pub dual: Vector,
}

impl L1HodgeState {
    /// Constructs the zero-state initialization of the PDHG iteration.
    /// Initializes `f`, `\bar{f}`, and `p` to zero vectors.
    pub fn try_new(graph: Arc<GraphState>) -> Result<Self, StateError> {
        let num_edges = graph.num_edges();
        if num_edges == 0 { return Err(StateError::EmptyGraph); }
        Ok(L1HodgeState {
            primal: Vector::zeros(num_edges),
            primal_bar: Vector::zeros(num_edges),
            dual: Vector::zeros(num_edges),
            graph,
        })
    }
}
```

---

## 2. Observables (Convergence Witnesses)

We eradicate raw `f64` tolerance checks buried in procedural loops. Instead, we project the `L1HodgeState` into pure observable metrics (Witnesses) that mathematically prove the topological trajectory of the state space.

```rust
pub struct HodgeConvergenceObservables;

impl HodgeConvergenceObservables {
    /// Computes the dual divergence: ||\delta^* p||.
    /// This witnesses the violation of the conservation law in the dual space.
    pub fn dual_divergence_norm(state: &L1HodgeState) -> f64 {
        todo!("Compute the L2-norm of the discrete codifferential applied to state.dual")
    }

    /// Computes the absolute magnitude of the primal step.
    /// Acts as the operational obstruction to the fixpoint.
    pub fn primal_step_change(prev: &L1HodgeState, next: &L1HodgeState) -> f64 {
        todo!("max_i |next.primal[i] - prev.primal[i]|")
    }

    /// The contraction witness: returns `true` iff the primal‑dual gap satisfies
    /// \( \Phi_{\text{gap}}(x^{k+1}) \le \rho \cdot \Phi_{\text{gap}}(x^k) \) with
    /// \( \rho = 1 / \sqrt{1 + \tau \sigma \|K\|^2} \)
    pub fn is_contractive(prev: &L1HodgeState, next: &L1HodgeState, tau: f64, sigma: f64) -> bool {
        let operator_norm = Self::incidence_operator_norm(&next.graph);
        let rho = 1.0 / (1.0 + tau * sigma * operator_norm * operator_norm).sqrt();
        let gap_prev = Self::primal_dual_gap(prev);
        let gap_next = Self::primal_dual_gap(next);
        gap_next <= rho * gap_prev
    }

    fn incidence_operator_norm(_graph: &GraphState) -> f64 {
        todo!("Compute spectral norm of the incidence matrix")
    }

    fn primal_dual_gap(_state: &L1HodgeState) -> f64 {
        todo!("Compute Φ_dual(p) + Φ_primal(f)")
    }
}
```

---

## 3. Operators (The Step Functor)

The core dynamics are housed in a stateless functor implementing `FixpointConverge`.

```rust
use crate::fixpoint::{FixpointConverge, ConvergenceError};

pub struct HodgePrimalDualStepOperator {
    pub tau: f64,   // Primal step size
    pub sigma: f64, // Dual step size
    pub theta: f64, // Over-relaxation parameter
    pub graph: Arc<GraphState>,
}

impl FixpointConverge for HodgePrimalDualStepOperator {
    type State = L1HodgeState;

    /// The pure Chambolle-Pock update.
    /// 1. Dual ascent: p_{k+1} = proj_{‖·‖_∞ ≤ 1}( p_k + σ K \bar{f}_k )
    /// 2. Primal descent: f_{k+1} = f_k - τ K^* p_{k+1}
    /// 3. Over-relaxation: \bar{f}_{k+1} = f_{k+1} + θ (f_{k+1} - f_k)
    fn step(&self, state: &Self::State) -> Result<Self::State, ConvergenceError> {
        let dual_next = todo!("Apply K to primal_bar, add scaled dual, project onto ℓ∞-ball");
        let primal_next = todo!("Apply adjoint K^* to dual_next, subtract from primal");
        
        let primal_bar_next = {
            let diff = &primal_next - &state.primal;
            &primal_next + self.theta * diff
        };

        let new_state = L1HodgeState {
            primal: primal_next,
            primal_bar: primal_bar_next,
            dual: dual_next,
            graph: self.graph.clone(),
        };

        if !HodgeConvergenceObservables::is_contractive(state, &new_state, self.tau, self.sigma) {
            return Err(ConvergenceError::ContractionViolation);
        }
        Ok(new_state)
    }

    fn is_fixpoint(&self, prev: &Self::State, next: &Self::State) -> bool {
        let diff = HodgeConvergenceObservables::primal_step_change(prev, next);
        diff < 1e-8 && HodgeConvergenceObservables::is_contractive(prev, next, self.tau, self.sigma)
    }
}
```

---

## 4. Algebra (The Fixpoint Runner)

By lifting the PDHG algorithm into a pure functor mapping $S \to S'$, we invoke the **Banach Fixed-Point Theorem**. The generic `fixpoint_bounded_recursion` functional handles the recursion.

```rust
use crate::error::SolverError;
use crate::fixpoint::fixpoint_bounded_recursion;

/// Public interface to solve the L₁‑Hodge decomposition.
/// Returns the final primal vector (exact part) and dual vector (irreducible part).
pub fn solve_l1_hodge(
    graph: Arc<GraphState>,
    max_depth: u64,
) -> Result<(Vector, Vector), SolverError> {
    
    let init_state = L1HodgeState::try_new(graph.clone())?;
    
    let operator = HodgePrimalDualStepOperator {
        tau: 0.99 / 8.0_f64.sqrt(), 
        sigma: 0.99 / 8.0_f64.sqrt(), 
        theta: 1.0,
        graph,
    };
    
    let final_state = fixpoint_bounded_recursion(
        operator,
        init_state,
        max_depth,
    )?;

    Ok((final_state.primal, final_state.dual))
}
```
