# Solver Roster

## Core Architectural Mandate

This module houses strictly lawful numerical and algebraic solvers. 

**ALL components in this directory adhere unconditionally to the Architectural Strict Decoupling Limit:**

1. **SOLVER CORE (pure)**: Solvers execute math. They compute purely deterministic physical limits (e.g., exact gradient spaces, irreducible harmonics, spectral sub-spaces, minimal cuts). They return raw topological/algebraic witnesses natively.
2. **ZERO HEURISTICS**: Solvers MUST NOT contain or act upon subjective policy. They cannot answer "Is this step good?". They never perform heuristic structural comparisons, rank answers using embedded objectives, or selectively clip topological states based on external preferences.
3. **ZERO EVALUATORS**: Solvers MUST NEVER contain evaluation booleans (e.g. `accepted = true`). All logic regarding acceptance or directional monotonicity (e.g., $Φ_1$ descent validation) is explicitly isolated to the external Engine `DescentEvaluator`.

---

## Solver Ordering Principles

These principles govern the recommended execution cascade across all domains:

1. **Start with Continuous → Discrete Transition**
   Solve relaxed, convex, or spectral approximations first. Use them to seed combinatorial or algebraic solvers.

2. **Leverage Decomposition Before Aggregation**
   Use ADMM, Dual Decomposition, Gomory-Hu, or Mayer-Vietoris to split complexity. Solve locally, then glue.

3. **Use Spectral & Hodge Methods as Topological Probes**
   They reveal irreducible obstructions, harmonic modes, and symmetry constraints.

4. **Delay Boolean/SAT Until Structure Is Refined**
   SAT/SMT are last-mile certifiers, not explorers.

5. **Never Use Evaluators Inside Solvers**
   All acceptance, scoring, and ranking logic is external (Engine / `DescentEvaluator`).

6. **Use Beam/Scored Paths Only in Orchestration Layer**
   `phi_descent_beam_search.rs` (in searches/operators) is invoked from the engine, not from within other solvers.

---

## Pipeline Integration Order

The central `OmegaEnginePipeline` (`omega_engine_pipeline.rs`) invokes solvers and searches in this fixed stage order. All post-Hodge stages are toggleable via `PipelineConfig`.

### Kaggle Lean Path (`PipelineConfig::kaggle()`)

```text
1. PARSE     → TraceStep + TraceDependency
2. GRAPH     → FinitePosetGraph + Section
3. HODGE     → solver_hodge_primal_dual_decomp → Φ decomposition
4. SCORE     → Verdict (Diamond / Coal / Goo / Void)
```

All optional stages disabled. Minimal compute path for Kaggle T4.

### Kaggle with Diagnostics (`PipelineConfig::kaggle().with_l1_witness(true)`)

```text
1. PARSE     → GRAPH → HODGE
2. L1_WITNESS → solver_l1_obstruction_witness
   → Certify Φ₁ via dual certificate (d₀ᵀφ = 0, ‖φ‖∞ ≤ 1, ⟨φ,h₁⟩ = Φ₁)
3. SCORE     → Verdict
```

### Research Full Path (`PipelineConfig::research()`)

```text
1. PARSE     → GRAPH → HODGE
2. L1_WITNESS → certified obstruction dual-certificate
3. PHARMACY  → AutopoieticPipeline operator repair (if Φ > ε)
4. SEARCH    → SearchCatalog (Beam + Grammar + Metamorphic)
   → Generates raw structural candidates (no scoring, no acceptance)
5. QUIP      → density matrix + Lindblad evolution
6. SCORE     → Verdict (may upgrade from Coal → Diamond after pharmacy)
```

> **Invariant**: Solvers compute, searches propose, evaluators judge. No solver or search module contains acceptance logic.

---

## Search Generators (searches/ directory)

The `SearchCatalog` is the entry point for all structural candidate generation. It is strictly a **proposal layer** — it generates raw candidates without scoring, ranking, or accepting.

### SearchCatalog::structural_default() execution order

```text
1. Beam (beam.rs)
   → Blind graph/τ expansion via structural operators:
     Bridge, Split, Sequence, Disambiguate, Decompose, Reconcile, LogicalRepair

2. Grammar (grammar.rs)
   → Syntax-guided production application. Fires rules whose preconditions hold.

3. Metamorphic (metamorphic.rs)
   → Equivalence-preserving transforms that reshape without changing structural class.
```

### Additional generators (registered separately)

```text
4. Constraint-filtered (constraint_satisfaction.rs)
   → Hard admissibility filters (arity, node count, edge count, self-loop, index-order)

5. Genetic (genetic.rs)
   → Crossover and mutation search over ArchitectureNode states

6. Simulated Annealing (simulated_annealing.rs)
   → Thermal probabilistic node walk proposals

7. MCTS Infrastructure:
   → search_mcts_scheduler.rs — node tree scheduler
   → search_mcts_bisimulation.rs — symmetry-equivalent state deduplication
   → search_mcts_unsat_ucb1.rs — UCB1-guided unsat resolution paths
   → search_mcts_distributed_coordinator.rs + worker.rs — parallel proposal jobs

8. Everett A20 (search_mcts_everett_a20.rs)
   → Many-worlds branching DAG tracker. Tracks quantum-like bifurcations.

9. Tangency Lift (tangency_lift.rs)
   → Tangency-based topological lift proposals
```

> **Design rule**: All search generators implement blind structural expansion. They MUST NOT invoke solvers, compute utilities, rank candidates, or gate candidates. Evaluation is strictly deferred to the topological evaluator (`DescentEvaluator`).

---

## Domain-Specific Solver Cascades

### Kaggle NVIDIA Nemotron (LLM Reasoning + Structured Logic)

Blends language, reasoning, and structured prediction — requiring symbolic grounding of LLM outputs via formal constraint satisfaction.

```text
1. solver_krylov_subspace.rs
   → Analyze attention/affinity graphs from LLM outputs for latent structure.

2. solver_hodge_primal_dual_decomp.rs
   → Decompose reasoning chains into exact/coexact/harmonic components.
   → Detect contradictions (non-exact forms) or missing premises (obstructions).

3. solver_l1_obstruction_witness.rs
   → Certify where reasoning fails to close (non-zero harmonic component).
   → Output *witnesses* of logical inconsistency.

4. solver_spectral_lanczos_evolution_density_matrices.rs
   → Model belief propagation as density matrix evolution over reasoning graph.

5. solver_cdcl.rs + solver_semantic_sat.rs
   → Encode cleaned logical fragments into SAT.
   → Resolve contradictions flagged by Hodge analysis.

6. solver_cadical_unsat_core.rs
   → If UNSAT, extract minimal contradiction core.
   → Feed back to LLM for repair.

7. phi_descent_beam_search.rs (Moved to searches/operators)
   → Rank candidate repairs via external Φ-functional evaluator (not in solver).

8. solver_fixpoint_bounded_recursion.rs
   → Ensure iterative LLM-solver loop converges within bounded steps.
```

**Why this order?**
- Hodge + Spectral tools act as reasoning quality filters.
- SAT solvers only see cleaned, topologically consistent fragments.
- Unsat-core localization enables explainable feedback to LLM.
- Beam scoring is deferred to orchestration (pure separation of concerns).

> **Critical Integration**: Wrap LLM output as a poset or sheaf of propositions → apply `solver_sheaf_contextuality_detector.rs` to detect global inconsistency.

---

### Kaggle Competitions (General ML / Optimization)

Most Kaggle problems are empirical optimization under uncertainty, but high ranks come from insightful structural modeling (graph-based features, constraints, invariants).

```text
1. solver_affine_feasibility_projector.rs
   → Enforce known physical/boundary constraints (e.g., probabilities ∈ [0,1]).

2. solver_diagonal_hessian_preconditioner.rs
   → Precondition gradient steps in model training or feature optimization.

3. solver_admm_consensus.rs
   → Distribute large-scale feature selection or imputation across shards.
   → Use L1 to induce sparsity in learned weights or embeddings.

4. solver_active_set_l1_refiner_posthoc_sparsity_sharpening.rs
   → After ADMM soft-thresholding, refine support set with IRLS for sharper sparsity.

5. solver_subgradient_l1.rs
   → Handle non-smooth objectives (e.g., MAE, robust regression).

6. solver_max_flow.rs + solver_gomory_hu.rs
   → Model feature interactions as graphs; detect bottlenecks or clusters.

7. solver_krylov_subspace.rs
   → Compute spectral properties of correlation or affinity matrices.
   → Detect multiscale structure (e.g., community detection in embeddings).

8. solver_holographic_attention_metric.rs
   → Quantify information flow across attention heads or model layers.

9. solver_zigzag_persistence.rs
   → Track topological features (connected components, loops) across data slices or time.

10. solver_groebner_basis.rs
    → If symbolic regression or invariant discovery is needed (e.g., physics-informed ML).

11. phi_descent_beam_search.rs
    → Rank model variants or pipeline configurations via external scoring.
```

**Why this order?**
- ADMM + L1 Refinement gives structured sparsity — crucial for interpretability and generalization.
- Gomory-Hu + Max Flow reveal latent dependency hierarchies in features.
- ZigZag Persistence detects nonlinear, evolving patterns beyond PCA.
- Groebner Basis can recover hidden conservation laws from data (e.g., in mechanical systems).

> **Pro Tip**: Use `solver_hodge_primal_dual_decomp.rs` on residual gradients to detect systematic model bias (harmonic residuals = unmodeled symmetry).

---

### Frontier Physics & Mathematics

For problems requiring maximal mathematical fidelity, cohomological reasoning, and algebraic certification (e.g., Navier-Stokes regularity, Yang-Mills mass gap, quantum gravity, Langlands program).

```text
1. solver_resolution_free_sheaf_cohomology.rs
   → Compute cohomology of moduli spaces or field configurations without resolution limits.

2. solver_hodge_primal_dual_decomp.rs
   → Split field configurations (e.g., gauge potentials) into exact, coexact, harmonic parts.
   → Identify topologically protected modes (harmonic forms = zero modes).

3. solver_l1_obstruction_witness.rs
   → Certify existence of L1-minimizing currents or defects (e.g., vortices, monopoles).

4. solver_sheaf_contextuality_detector.rs
   → Test whether local quantum observables can be glued globally (Bell-type contextuality).

5. solver_tqft_reasoning_path_validator.rs
   → Validate consistency of cobordism-style reasoning steps in quantum gravity proofs.

6. solver_mayer_vietoris_gluing.rs
   → Patch local solutions (e.g., Ricci flow patches) into global manifold.

7. solver_krylov_subspace.rs + solver_spectral_lanczos_evolution_density_matrices.rs
   → Evolve quantum states under non-perturbative Hamiltonians.

8. solver_algebraic_connectivity_gap.rs
   → Measure spectral gaps in configuration space graphs (e.g., for ergodicity).

9. solver_langlands_automorphic_matcher.rs
   → Match automorphic representations to Galois-side data via Hecke operator spectra.

10. solver_groebner_basis.rs + solver_hilbert_basis.rs
    → Solve Diophantine constraints in string compactifications or lattice models.

11. solver_z3_interface.rs (once repaired)
    → Certify formal logical consistency of proof steps (e.g., in HoTT-inspired systems).

12. solver_zigzag_persistence.rs
    → Track homological features across renormalization group flows or filtration scales.
```

**Why this order?**
- Sheaf cohomology + Hodge theory are foundational in modern mathematical physics.
- TQFT validator + Mayer-Vietoris ensure global consistency of local patches — essential in quantum gravity.
- Langlands matcher operates at the frontier of number theory and QFT.
- Groebner + Hilbert solve integer constraint problems in Calabi-Yau manifolds or lattice QCD.

> **Example (Yang-Mills existence and mass gap):**
> - `solver_hodge_primal_dual_decomp.rs` — isolate harmonic connections (instantons)
> - `solver_l1_obstruction_witness.rs` — prove energy gap via minimal current
> - `solver_zigzag_persistence.rs` — show topology change is suppressed at large scales

---

## General Solver Cascade Pattern

Across all domains, a universal 8-phase cascade emerges:

```text
Phase 1  [Spectral / Topological Probe]
         → solver_krylov_subspace.rs, solver_algebraic_connectivity_gap.rs

Phase 2  [Geometric Decomposition]
         → solver_hodge_primal_dual_decomp.rs, solver_mayer_vietoris_gluing.rs

Phase 3  [Constraint Projection]
         → solver_affine_feasibility_projector.rs, solver_l1_projector.rs

Phase 4  [Optimization / Flow]
         → solver_admm_consensus.rs, solver_max_flow.rs

Phase 5  [Sparsification / Sharpening]
         → solver_subgradient_l1.rs, solver_active_set_l1_refiner_posthoc_sparsity_sharpening.rs

Phase 6  [Combinatorial Certification]
         → solver_cdcl.rs, solver_cadical_unsat_core.rs

Phase 7  [Algebraic Closure]
         → solver_groebner_basis.rs, solver_langlands_automorphic_matcher.rs

Phase 8  [Orchestration & Ranking]
         → (External) phi_descent_beam_search.rs + descent_evaluator.rs
```

---

## Domain Summary

| Use Case | Key Solvers | Purpose |
|----------|-------------|---------|
| **Nemotron / LLM Reasoning** | Hodge, CDCL, Unsat-Core, Krylov | Detect and repair logical inconsistencies in LLM outputs |
| **General Kaggle** | ADMM, L1 Refiner, Gomory-Hu, ZigZag | Structured sparsity, feature graphs, topological insight |
| **Frontier Physics/Math** | Sheaf Cohomology, TQFT Validator, Langlands Matcher | Global consistency, symmetry, formal certification |

---

## Operational Notes

1. **`solver_z3_interface.rs`** remains disabled until the CMake/z3-sys build is stable. Plan to re-enable for proof certification in high-assurance domains.

2. **FHS Staircase Detection** (planned): Detect stepwise structure in loss/energy landscapes.
   - Primary tool: `solver_zigzag_persistence.rs` — detect stepwise birth/death of components.
   - Secondary: `solver_krylov_subspace.rs` — spectral clustering for metastable states.
   - Implementation target: `detector_fhs_staircase.rs` (future module).

3. **Unit test priorities** for existing solvers:
   - `solver_hodge_primal_dual_decomp.rs`: Cycle graph (harmonic 1-form), tree (no harmonic), torus (non-trivial).
   - `solver_l1_obstruction_witness.rs`: Verify dual certificate satisfies $\|\lambda\|_\infty \leq 1$.
   - `solver_tqft_reasoning_path_validator.rs`: Validate composition of three cobordisms.

4. **Planned future solvers** (not yet implemented):
   - `solver_ech.rs` — Embedded Contact Homology analog (symplectic topology)
   - `solver_tropical.rs` — Tropical geometry solver (min-plus algebra, polyhedral complexes)

5. **Search integration**: The `SearchCatalog` is now wired into the pipeline at Stage 4 (SEARCH). It dispatches Beam, Grammar, and Metamorphic generators by default. Additional generators (Genetic, MCTS, Everett) can be registered manually. MCTS was never a solver — it is a search generator and lives in `searches/`.

---

## Solver File Reference

### Continuous & Convex Optimization
* **`solver_admm_consensus.rs`**: ADMM Consensus Solver for L1 Hodge Minimization. Distributes smooth least squares and L1 proximal (soft-thresholding) operators into localized nodes for massive parallel scaling.
* **`solver_active_set_l1_refiner_posthoc_sparsity_sharpening.rs`**: Active Set L1 Refiner. Numerically tightens sparsity using unconstrained Iteratively Reweighted Least Squares (IRLS) after soft-thresholding identifies the support graph. 
* **`solver_dual_decomposition_lagrangian.rs`**: Lagrangian Dual Decomposition. Decomposes constrained global network objective flows into strictly independent localized vertex sub-problems utilizing dual variable feedback.
* **`solver_subgradient_l1.rs`**: Subgradient method specifically optimized for minimizing L1 (absolute) obstruction metrics.
* **`solver_l1_projector.rs`**: Standard continuous projection onto L1 constraints.
* **`solver_diagonal_hessian_preconditioner.rs`**: Matrix scaling utility that isolates and computes diagonal Hessian approximations to accelerate convergence locally.
* **`solver_affine_feasibility_projector.rs`**: Computes deterministic projections onto algebraic affine feasibility sets.
* **`solver_exact_newton_step.rs`**: Direct second-order solver step computation for unmodified non-linear descent.
* **`solver_schur_complement.rs`**: Direct solver techniques utilizing Schur complement structures for block matrix inversion and sub-structuring.
* **`solver_capacity_witness.rs`**: Computes deterministic canonical selectors for admissible symplectic/capacity witness sets at varied tangency constraints.

### Spectral & Representation Theory
* **`solver_krylov_subspace.rs`**: Core Krylov Subspace/Lanczos numerical eigen-solver. Determines spectral edges (e.g., spectral gap, condition numbers, ground eigenspace limit shapes) of sparse system topology operators. Supports exact rational matrix verification, and quantum Hamiltonian time-evolution.
* **`solver_spectral_lanczos_iteration.rs`**: Bare-metal structural framework routines underpinning dense and sparse Lanczos decomposition operations sequence. 
* **`solver_spectral_lanczos_evolution_density_matrices.rs`**: Evolve states through exponential scaling/operators acting on density matrices efficiently through Krylov subspaces. 
* **`solver_sheaf_svd_analysis.rs`**: Sheaf Singular Value Decomposition Analysis. Generates local spectra and differential properties from underlying Sheaf structures.
* **`solver_algebraic_connectivity_gap.rs`**: Computes the strict algebraic connectivity (Fiedler value) and spectral gaps for topology operators.
* **`solver_fourier_transform_on_posets.rs`**: Performs frequency decomposition and transformation native to poset geometries.
* **`solver_langlands_automorphic_matcher.rs`**: Implements discrete/syntactic pattern matching utilizing group action orbits and Hecke-like operator sequence spectra.

### Algebraic & Differential Cohomology (Topology)
* **`solver_hodge_primal_dual_decomp.rs`**: Hodge Primal-Dual Decomposition framework. Using a generalized Primal-Dual Hybrid Gradient (PDHG / Chambolle-Pock), it extracts mathematically guaranteed exact, co-exact, and harmonic (irreducible) sub-components from differential forms across posets. 
* **`solver_l1_obstruction_witness.rs`**: Extracts and mathematically certifies the exact L1 obstruction witness from Hodge decomposition.
* **`solver_groebner_basis.rs`**: Symbolic computational algebraic geometry tool. Solves non-linear polynomial systems formally by distilling them into simplified multi-variate Groebner bases.
* **`solver_hilbert_basis.rs`**: Calculates integral affine cone boundaries and generating sets for diophantine logic limitations.
* **`solver_mayer_vietoris_gluing.rs`**: Computes topological patching logic linking intersecting homological sequences globally.
* **`solver_resolution_free_sheaf_cohomology.rs`**: Algorithmic extraction of cellular cohomology unconstrained by typical resolution bounds.
* **`solver_zigzag_persistence.rs`**: Implements topological data analysis methods tracing homological features through varied filtrations.
* **`solver_sheaf_contextuality_detector.rs`**: Exact finite-context gluing witness generator for constant proposition presheaves. Evaluates Cech 1-cochains.
* **`solver_tqft_reasoning_path_validator.rs`**: Checks algebraic composability of reasoning paths modeled rigorously as sequential cobordism-like Topological Quantum Field Theory (TQFT) transitions.

### Formal Boolean & Constraints Satisfiability (SAT / SMT)
* **`solver_cdcl.rs`**: Conflict-Driven Clause Learning (CDCL) core logic boolean satisfiability solver.
* **`solver_semantic_sat.rs`**: Custom topological satisfiability constraint solving wrapper utilizing semantic mapping. 
* **`solver_cadical_unsat_core.rs`**: Unsat-Core Localizer interface. Bridges into CaDiCaL, functioning strictly to pinpoint contradictory bounds mapping into indexical geometry witnesses (Ring-0) returning an algebraic `UnsatCoreLocalization`.
* **`solver_z3_interface.rs`**: *(DISABLED)* SMT solver integration backend binding directly to Z3. Drives formal logical system-bound queries. (Temporarily commented out to unblock cargo test natively; user must repair CMake/z3-sys locally to restore).
* **`solver_witten.rs`**: The Witten Solver. Performs intuitionistic/Heyting constraint solving, subobject classifier term unification, and synthesizes fragments directly over the Omega Intermediate Representation (IR).

### Quantum & Lattice Field Theory
* **`solver_complex_langevin.rs`**: Integrates Langevin dynamic fields using adaptive step sizing and explicit runaway detection over real noise / imaginary drift regimes.
* **`solver_gauge_cooling.rs`**: Re-unitarizes non-compact flows during stochastic sampling. Incorporates advanced adaptive scaling over SU(3) polar projections.
* **`solver_lefschetz_thimble.rs`**: Hybrid Monte Carlo and continuous flows acting natively over Lefschetz Thimble manifolds for solving complex sign problems via steep descents.
* **`solver_hybrid_cl_thimble.rs`**: Orchestrator bridging Parallel Tempering dynamics between Complex Langevin diffusions and Thimble flow regimes.
* **`solver_algebraic_multigrid.rs`**: Preconditioned Algebraic Multigrid (AMG) structural solver running CGNR inverted iteration paths over staggered matrices (Dirac operators).
* **`solver_descent_evaluator.rs`**: Pure evaluation metric calculator for $\Phi_1$, $\Gamma_2$, and global monotonicity constraints. Evaluates proposed transitions but makes no blind decisions.

### Graph & Combinatorial Theory
* **`solver_max_flow.rs`**: Implements continuous edge optimization algorithms for maximum capacity flow bounding and bottleneck analysis.
* **`solver_gomory_hu.rs`**: Gomory-Hu Tree algorithm module. Extracts all-pairs minimum graph cuts systematically with minimal sequential max-flow queries.
* **`solver_minimal_vertex_cover_exact.rs`**: Computes minimum vertex cover sets rigorously over topological complexes.
* **`solver_holographic_attention_metric.rs`**: Direct transform evaluating boundary cut areas and geodesic bounding structures from abstract local attention/affinity density matrices.

### Iterative & Constructive Backends
* **`solver_sat_core_repair_convergence_loop.rs`**: Explicit convergence driver that alternates projection strategies between combinatorial constraints (SAT) and continuous manifold projections in orchestrations.
* **`solver_fixpoint_bounded_recursion.rs`**: Recursive iteration bounds checker implementing limit tests and halting criteria over self-referential graph sequences limit loops.
* **`solver_try_fold_healing_topology.rs`**: Algorithmic sub-routine folding logical healing graphs back across categorical inconsistencies iteratively. 
* **`phi_descent_beam_search.rs`**: Beam evaluation backend (moved to searches/operators).

---
*Note: Any output evaluations (e.g. ranking boolean flags like `is_dominant`, `accepted`) previously generated inside these modules have been surgically purged and moved to the external `descent_evaluator.rs` / `functionals/` loop logic. The directory is purely structural.*
