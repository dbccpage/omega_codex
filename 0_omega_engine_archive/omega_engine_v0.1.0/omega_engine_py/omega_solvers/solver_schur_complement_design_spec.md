# `solver_schur_complement.rs` — Functorial Block Matrix Elimination
**Phase:** Phase 3.5 (R/G/B Pipeline)
**Agent:** 🔵 Blue Team (Architect)
**Target:** `solver_schur_complement.rs`

## Axiomatic Preamble

The legacy Schur complement solver operates entirely on disconnected `DMatrix<f64>` objects using raw dense algebra (LU, Cholesky). In the Omega Engine universe, block matrices are not numerical grids; they are partitioned subcomplexes of the `GraphState`. The Schur complement $S = D - C A^{-1} B$ is mathematically equivalent to **marginalizing out** a subcomplex (or computing the persistent homology of a quotient space).

We must lift this module from raw linear algebra into a functorial topological reduction.

---

### 1. Base Types (The Topological State)

We reject raw dense matrices. The Schur Complement operates on a partitioned `GraphState` (a subcomplex and its boundary).

```rust
use crate::topology::{GraphState, Subcomplex};

/// A topologically certified block partition of the GraphState.
/// Represents the boundary operator ∂ split into interior (A), boundary (B, C), and exterior (D) domains.
#[derive(Clone)]
pub struct PartitionedComplex {
    pub graph: GraphState,
    pub block_a: Subcomplex, // The interior to be marginalized
    pub block_b: Subcomplex, // Boundary connections
    pub block_c: Subcomplex, // Boundary connections
    pub block_d: Subcomplex, // The exterior
}

/// The state during differentiable Schur elimination (Reverse Mode).
/// Entirely immutable and cached for exact pullback.
#[derive(Clone)]
pub struct SchurEliminationContext {
    pub original: PartitionedComplex,
    pub quotient_graph: GraphState, // The graph after A is marginalized out
}
```

---

### 2. Observables (The Witnesses)

In the legacy code, the check for invertibility is `a.lu().solve(b).ok_or("singular")`. In the Omega Engine, invertibility is a topological invariant corresponding to the absence of $0$-th homology (Betti-0) in the interior block.

```rust
pub trait SchurObservables {
    /// Witness that Block A is invertible by proving its subcomplex has trivial homology.
    fn verify_interior_homology(&self) -> Result<(), TopologicalObstruction>;
    
    /// Compute the \ell^1-deficit of the resulting quotient graph.
    fn marginal_deficit(&self) -> f64;
}
```

---

### 3. Operators (The Functor)

The Schur complement is an exact categorical functor that maps a partitioned graph into a smaller, dense quotient graph.

```rust
/// The categorical functor performing Schur elimination.
/// It projects the GraphState onto the exterior block D.
pub struct SchurEliminationFunctor;

impl SchurEliminationFunctor {
    /// Pure morphism: PartitionedComplex -> SchurEliminationContext
    /// Maps the sparse/dense topological boundaries into the exact quotient state.
    pub fn eliminate_interior(
        &self, 
        state: &PartitionedComplex
    ) -> Result<SchurEliminationContext, ConvergenceError> {
        // ... Pure functional implementation using nalgebra/sprs internally ...
        // NO in-place mutation of the GraphState.
        todo!("Implement pure D - C A^{-1} B mapping into a new GraphState")
    }

    /// The pullback functor (Reverse Mode AD).
    /// Maps the upstream topological gradients back to the original subcomplexes.
    pub fn pullback(
        &self, 
        context: &SchurEliminationContext, 
        upstream_gradient: &GraphState
    ) -> Result<PartitionedComplex, ConvergenceError> {
        todo!("Implement the functional reverse-mode gradient mapping")
    }
}
```

---

### 4. Algebra (The Combinator)

The Schur operation is a direct elimination, so it does not require `FixpointConverge`. However, it forms the exact algebraic reduction step used inside the ADMM and Krylov subspace solvers when projecting down onto active sets.

---

### 5. Integration Test Spec

To guarantee the Green Team executes this accurately, they must write `tests/integration_solver_schur.rs` enforcing the following:

1. **Setup:** Construct a `GraphState` with an explicit bipartition (e.g., a bipartite graph where Block A is one partition).
2. **Execute:** Run the `SchurEliminationFunctor::eliminate_interior`.
3. **Assert:** The resulting `quotient_graph` must have exactly $|D|$ vertices.
4. **Assert:** Evaluate the `pullback` gradient on an identity differential. The recombined gradient complex must exactly equal the initial dimensions of the partitioned graph, confirming the categorical pullback is exact and loss-free.
