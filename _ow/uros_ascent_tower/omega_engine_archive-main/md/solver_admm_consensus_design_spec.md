# `solver_admm_consensus.rs` — Categorical Design Spec
**Phase:** Phase 3 (The Solvers & Searches SAGA)
**Agent:** 🔵 Blue Team (Architect)
**Target:** `solver_admm_consensus.rs`

## Axiomatic Preamble
This file must be lifted from procedural loops and continuous heuristics into a purely typed, category-theoretic homological runtime over `FiniteDirectedGraph`. ADMM is traditionally a procedural iteration of `f`, `y`, `u` vectors to minimize L1 norm, but we must formalize it as a `FixpointConverge` sequence over a persistent state.

### 1. Loop Eradication
- The `(0..config.max_iterations).for_each` loop must be entirely removed.
- ADMM step must be modeled as a contractive endofunctor `AdmmConsensusFunctor` that implements `FixpointConverge<AdmmState>`.
- `AdmmState` will contain the current `f` (vertex potential), `y` (auxiliary/soft-thresholded), `u` (dual), as well as topological configuration invariants (the B matrix, Cholesky factor, etc).
- The `fixpoint_bounded_recursion` runner handles the iteration bounds algebraically.

### 2. Topological Base Types
- The state should be an immutable snapshot of the optimization variables at step $k$.
- We still use `DVector<f64>` as the inner representation of real-valued sheaves because we are computing L1 over the `GraphState` edges, but the iteration itself is lifted to a categorical morphism.
- "Adaptive $\rho$" will be modeled as a scaling operation within the `step` morphism if needed, or mapped into `AdmmState`.

### 3. Integration Test Mapping
- The `make_path_graph` and `make_cycle_graph` test stubs will remain but adapt to the `fixpoint_bounded_recursion` call signature.
- Tests will prove strict categorical convergence without `NaN` limits, asserting `has_converged` gracefully handles both topological consensus and cyclic residues.
