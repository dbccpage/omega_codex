> **ARCHITECTURAL BOUNDARY UPDATE:** This solver generates an L5-compatible structural proposal. It requires validation by the TCB if exact certificates are not natively generated.
> 
# `solver_cadical_unsat_core.rs` — Categorical Design Spec
**Phase:** Phase 3 (The Solvers & Searches SAGA)
**Agent:** 🔵 Blue Team (Architect)
**Target:** `solver_cadical_unsat_core.rs`

## Axiomatic Preamble
This file must be lifted from procedural loops and continuous heuristics into a purely typed, category-theoretic homological runtime over `FiniteDirectedGraph`.

### 1. Loop Eradication
- Identify all `while` and `for` loops.
- Map exactly how these loops will be replaced by `FixpointConverge` (for solvers) or `CertifiedSelectionFunctional` (for searches).
- Define the categorical aggregator (e.g., `fold`, `map`) over the `GraphState`.

### 2. Topological Base Types
- Remove all raw continuous arrays (`Vec<f64>`, `DMatrix<f64>`) and Euclidean grids (`LatticeGeometry`).
- Define the boundary object embedding the `GraphState` (e.g. `VectorL1`, `Presheaf`).

### 3. Open Questions for Synthesis
- (List any domain-specific obstructions or mathematical ambiguities here that require LLM Cage Prompt resolution).

### 4. Integration Test Mapping
- Define the mock `GraphState` needed to test the strict categorical convergence of `solver_cadical_unsat_core` without `NaN` limits.
