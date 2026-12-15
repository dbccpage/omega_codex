# `solver_gomory_hu.rs` — Categorical Design Spec
**Phase:** Phase 3 (The Solvers & Searches SAGA)
**Agent:** 🔵 Blue Team (Architect)
**Target:** `solver_gomory_hu.rs`

## Axiomatic Preamble
Gomory-Hu tree construction is classically $N-1$ minimum cut queries stitched together procedurally. We will recast this as a functor over the presheaf of graph partitions. Random sampling must be completely removed in favor of `CertifiedSelectionFunctional`.

### 1. Loop Eradication
- The `for _ in 1..n` loop in `GomoryHuTree::build` will be replaced by `GomoryHuExpansionFunctor` implementing `FixpointConverge<GomoryHuState>`.
- `min_cut` tree traversal (`while let Some(u) = queue.pop_front()`) will be refactored into a `fold` or a topological path-finding functor, bounding the recursion.
- `HierarchicalClustering` `for` loops and Union-Find mutations must be structurally isolated or made purely functional.

### 2. Topological Base Types
- `GomoryHuState` will be defined as an immutable snapshot of: `tree` (the partially built Gomory-Hu edges), `super_nodes` (the active topological boundaries), and `capacities`.
- The `MaxFlowSolver` acts as an external oracle (or another functor) that resolves the cut at each step.
- Continuous random variables (`rand::random::<f64>()`) in `sample_random_cut` and MCMC are BANNED. We replace `CutWeighting` with a discrete topological ranking (e.g. eigenvalue centrality or spectral gap), mapping to `CertifiedSelectionFunctional`.

### 3. Integration Test Mapping
- The `build` test should demonstrate that `fixpoint_bounded_recursion` cleanly constructs the exact Gomory-Hu tree for a mock `FiniteDirectedGraph` without internal procedural loops.
