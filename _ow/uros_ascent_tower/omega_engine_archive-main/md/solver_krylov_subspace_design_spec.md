# `solver_krylov_subspace.rs` — Categorical Spectral Lanczos Functor
**Phase:** Phase 3.5 (R/G/B Pipeline)
**Agent:** 🔵 Blue Team (Architect)
**Target:** `solver_krylov_subspace.rs`

## Axiomatic Preamble

The legacy `solver_krylov_subspace.rs` contains massive, procedural `for` loops mutating state vectors inside `parallel_lanczos` and `compute_spectrum`. It relies heavily on floating-point iteration to construct the Krylov subspace.

In the Omega Engine, the construction of a Krylov subspace $\mathcal{K}_k(A, v)$ over the discrete $\ell^1$-vacuum is an expansion of a **Presheaf** over the graph vertices. The Lanczos step must be stripped of its mutable arrays and implemented as a strict `FixpointConverge` mapping that terminates algebraically when the spectral bound is achieved.

---

### 1. Base Types (The Topological State)

We reject raw `Vec<Complex64>` state vectors mutating in a loop. The state of the Krylov solver is an immutable snapshot of the expanding subspace.

```rust
use crate::topology::GraphState;
use crate::solvers::fixpoint_converge::FixpointConverge;

/// Immutable snapshot of the Krylov Subspace at depth k.
#[derive(Clone)]
pub struct KrylovState {
    pub graph: GraphState,
    pub v_cur: VectorL1,     // Current Lanczos vector
    pub v_prev: VectorL1,    // Previous Lanczos vector
    pub alpha: Vec<f64>,     // Diagonal of the tridiagonal projection
    pub beta: Vec<f64>,      // Sub-diagonal
    pub residual_norm: f64,  // The absolute \ell^1-deficit of the expansion
    pub depth: usize,
}

impl KrylovState {
    pub fn try_new(graph: GraphState, initial_vector: VectorL1) -> Self {
        todo!("Construct the pure k=0 state")
    }
}
```

---

### 2. Observables (The Witnesses)

The algorithm must determine the principal eigenpair. The observables are the spectral boundaries of the $\ell^1$-deficit.

```rust
pub trait KrylovObservables {
    /// Compute the exact dominant eigenvalue of the current tridiagonal projection.
    fn extremal_spectral_bound(&self) -> f64;
    
    /// Witness the convergence by evaluating the topological gap \beta_k.
    fn subspace_deficit(&self) -> f64;
}
```

---

### 3. Operators (The Functor)

The mutation loop `for _ in 0..self.max_iterations { ... }` is **BANNED**. The Lanczos projection is a functor `KrylovState -> KrylovState`.

```rust
/// The pure transition operator for one step of the Lanczos iteration.
pub struct KrylovStepOperator<'a> {
    pub hermitian_op: &'a SparseHerm, // Represents the Graph adjacency or Laplacian
    pub tolerance: f64,
}

impl<'a> FixpointConverge for KrylovStepOperator<'a> {
    type State = KrylovState;

    /// Pure transition: S_k -> S_{k+1}
    fn step(&self, state: &Self::State) -> Result<Self::State, ConvergenceError> {
        // PROHIBITED: mutating `w` inside a loop.
        
        // 1. Functional matrix-vector multiply
        let mut w = state.hermitian_op.apply(&state.v_cur);
        
        // 2. Functional dot products
        let alpha_k = state.v_cur.inner_product(&w).re;
        
        // 3. Functional orthogonalization
        let beta_prev = state.beta.last().copied().unwrap_or(0.0);
        let w_ortho = w.zip_map_three(&state.v_cur, &state.v_prev, |wi, vi, vp| {
            wi - alpha_k * vi - beta_prev * vp
        });
        
        let beta_k = w_ortho.l1_norm();
        let new_v = w_ortho.scale(1.0 / (beta_k + 1e-16));
        
        let mut new_alpha = state.alpha.clone();
        new_alpha.push(alpha_k);
        
        let mut new_beta = state.beta.clone();
        new_beta.push(beta_k);

        Ok(KrylovState {
            graph: state.graph.clone(),
            v_cur: new_v,
            v_prev: state.v_cur.clone(),
            alpha: new_alpha,
            beta: new_beta,
            residual_norm: beta_k,
            depth: state.depth + 1,
        })
    }

    fn is_fixpoint(&self, prev: &Self::State, next: &Self::State) -> bool {
        next.residual_norm < self.tolerance
    }
}
```

---

### 4. Algebra (The Fixpoint Runner)

Because `KrylovStepOperator` implements `FixpointConverge`, the actual iteration is handled entirely by the `fixpoint_bounded_recursion` runner. The dimension of the Krylov subspace grows organically until $\beta_k < \epsilon$, triggering the fixpoint halt condition perfectly in line with the Banach contraction limit.

---

### 5. Integration Test Spec

To guarantee the Green Team executes this accurately, they must write `tests/integration_solver_krylov.rs` enforcing the following:

1. **Setup:** Construct a `KrylovState` over a $10 \times 10$ fully-connected topological graph.
2. **Execute:** Run the `fixpoint_bounded_recursion(KrylovStepOperator)`.
3. **Assert:** The solver MUST halt via the fixpoint condition before reaching the maximum bound (`state.residual_norm < tolerance`).
4. **Assert:** Extract the dominant eigenvalue from the resulting tridiagonal matrix and verify it perfectly matches the analytically calculable principal spectral gap of the $10 \times 10$ full graph.
