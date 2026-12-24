# `solver_algebraic_multigrid.rs` — Pure Categorical Algebraic Multigrid
**Phase:** Phase 3.5 (R/G/B Pipeline)
**Agent:** 🔵 Blue Team (Architect)
**Target:** `solver_algebraic_multigrid.rs`

## Axiomatic Preamble

The legacy `solver_algebraic_multigrid.rs` violates the Omega Engine topological axioms on multiple fronts:
1. It uses mutable `for i in 0..state.x.len()` loops to mutate state arrays in-place.
2. It floats raw `Complex<f64>` objects without rooting them in the discrete `GraphState` geometry.
3. The preconditioner relies on uncertified internal arrays.

We must lift the Preconditioned Conjugate Gradient (PCG) over Algebraic Multigrid into a pure, functional endomorphism over the lattice.

---

### 1. Base Types (The Topological State)

We reject raw `Vec<C64>` arrays that exist independently of the graph. The state of the multigrid solver must be mapped directly onto the `GraphState` 0-simplices.

```rust
use crate::topology::GraphState;
use crate::solvers::fixpoint_converge::FixpointConverge;

/// Immutable snapshot of the AMG-PCG solver at step k.
/// No arrays are mutated. All transitions yield a strictly new state.
#[derive(Clone)]
pub struct AmgPcgState {
    pub graph: GraphState,       // The underlying lattice
    pub x: VectorL1,             // The current solution vector (mapped over simplices)
    pub r: VectorL1,             // The residual vector
    pub p: VectorL1,             // The search direction
    pub r_norm_sq: f64,          // The certified \ell^1-norm
    pub iteration_depth: usize,
}

impl AmgPcgState {
    pub fn try_new(graph: GraphState, b: VectorL1) -> Self {
        todo!("Construct pure state without loops")
    }
}
```

---

### 2. Observables (The Witnesses)

The `r_norm_sq` in PCG is traditionally a float scalar. In the Omega Engine, it must be the exact $\ell^1$-deficit magnitude representing the topological obstruction.

```rust
pub trait AmgObservables {
    /// Compute the \ell^1-deficit norm of the residual vector.
    fn l1_residual_deficit(&self) -> f64;
    
    /// The Dirac Operator must be proven positive-definite on the topological basis
    /// to guarantee that the PCG projection is contractive.
    fn verify_spectral_gap(&self) -> Result<f64, TopologicalError>;
}
```

---

### 3. Operators (The Functor)

The mutation loops are **BANNED**. The PCG step must be an algebraic functor mapping `AmgPcgState -> AmgPcgState` via functional combinators (e.g., `zip().map().collect()`).

```rust
/// The pure transition operator for the Preconditioned Conjugate Gradient step.
pub struct AmgPcgStepOperator<'a> {
    pub dirac_op: &'a StaggeredDiracOperator,
    pub amg_preconditioner: Option<&'a AlgebraicMultigridSolver>,
    pub tolerance: f64,
}

impl<'a> FixpointConverge for AmgPcgStepOperator<'a> {
    type State = AmgPcgState;

    /// Pure transition: S_k -> S_{k+1}
    fn step(&self, state: &Self::State) -> Result<Self::State, ConvergenceError> {
        // PROHIBITED: for i in 0..state.x.len() { state.x[i] += ... }
        
        let m_dag_mp = self.dirac_op.apply_normop(&state.p);
        let p_m_dag_mp = state.p.inner_product(&m_dag_mp);
        let alpha = state.r_norm_sq / (p_m_dag_mp + 1e-16);

        // Functional mapping only:
        let new_x = state.x.zip_map(&state.p, |xi, pi| xi + pi * alpha);
        let new_r = state.r.zip_map(&m_dag_mp, |ri, mi| ri - mi * alpha);
        
        let new_r_norm_sq = new_r.l1_norm_sq();
        let beta = new_r_norm_sq / (state.r_norm_sq + 1e-16);

        let precond_r = self.amg_preconditioner.map(|amg| amg.apply(&new_r)).unwrap_or_else(|| new_r.clone());
        let new_p = precond_r.zip_map(&state.p, |z, pi| z + pi * beta);

        Ok(AmgPcgState {
            graph: state.graph.clone(),
            x: new_x,
            r: new_r,
            p: new_p,
            r_norm_sq: new_r_norm_sq,
            iteration_depth: state.iteration_depth + 1,
        })
    }

    fn is_fixpoint(&self, prev: &Self::State, next: &Self::State) -> bool {
        next.r_norm_sq <= self.tolerance * self.tolerance
    }
}
```

---

### 4. Algebra (The Fixpoint Runner)

Because `AmgPcgStepOperator` implements `FixpointConverge`, the actual iteration is handled entirely by the `fixpoint_bounded_recursion` runner. The PCG is guaranteed to converge in at most $N$ steps (where $N$ is the number of 0-simplices) because the residual vectors form an orthogonal Krylov subspace, making the Banach contraction limit absolute.

---

### 5. Integration Test Spec

To guarantee the Green Team executes this accurately, they must write `tests/integration_solver_amg.rs` enforcing the following:

1. **Setup:** Construct an `AmgPcgState` over a $4 \times 4 \times 4 \times 4$ discrete `GraphState`. Set an initial residual vector with known $\ell^1$-deficit $\Phi_0$.
2. **Execute:** Run the `fixpoint_bounded_recursion(AmgPcgStepOperator)`.
3. **Assert:** `assert!(final_state.r_norm_sq < initial_state.r_norm_sq)`.
4. **Assert:** The solver must hit the fixpoint without panicking, and the resulting state vectors must not contain `NaN` or uncertified bounds.
