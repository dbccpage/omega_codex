# Search Generators Directory

This directory contains the authentic search algorithms and algorithms used to explore and generate structural candidate proposals in the $\Omega$-engine.

These files serve exclusively as structural expansion algorithms (generating topologies, tracking equivalence classes, making tree steps) rather than evaluating or judging candidate fitness, deferring evaluation strictly to the topological evaluator.

## Active Modules

These modules are compiled and active in `mod.rs`:

- **`beam.rs`**: Implements sub-symbolic Beam Search candidate generation. Produces unscored graph and $\tau$ candidates blindly without invoking evaluators.
- **`constraint_satisfaction.rs`**: Hard structural admissibility filters such as arity, node, edge, self-loop, and index-order constraints.
- **`genetic.rs`**: Implements Genetic Algorithm based crossover and mutation structural search over `ArchitectureNode` states.
- **`grammar.rs`**: Grammar-guided structural generation. Applies only syntactic productions whose preconditions hold.
- **`metamorphic.rs`**: Metamorphic transforms that generate equivalent structural representations without scoring or acceptance.
- **`search_mcts_anf_synthesis.rs`**: Constructive search engine for finite 8-bit expression synthesis. Discovers the smallest algebra needed to express a function via ANF/WHT invariants, obstruction detection, exhaustive operator-set search, and constrained AST synthesis.
- **`search_mcts_bisimulation.rs`**: Implements a bisimulation equivalence tracker for MCTS. Tracks symmetry-equivalent structural states to deduplicate search branches.
- **`search_mcts_curvature.rs`**: MCTS solver navigating non-Euclidean search spaces using geometric curvature flows.
- **`search_mcts_everett_a20.rs`**: Many-Worlds Everett-branching DAG tracker. Uses `EverettArena` and `EverettNode` logic to track quantum-like bifurcations in generated states during search.
- **`search_mcts_scheduler.rs`**: Architecture-level MCTS node tree scheduler used to orchestrate node states and transitions natively in Rust.
- **`simulated_annealing.rs`**: Implements Simulated Annealing generating structural proposals through thermal probabilistic node walks.
- **`tangency_lift.rs`**: Tangency-based topological lift proposals for mathematical spaces.
- **`topos_search.rs`**: Defines the `CertifiedSelectionFunctional` trait for topological MCTS and search, providing deterministic certified selection and deficit back-propagation over lattice poset states.

### `operators/` Submodule

- **`operators/phi_descent_beam_search.rs`**: Parallel, beam-pruned Phi descent search operator. Defines the `PhiDescentCandidate` trait for iterative structural cost minimization (e.g., Hodge-Cech energy) with estimation-based sorting, beam pruning, parallel exact evaluation, and strict descent enforcement.

## Commented-Out / Inactive Modules

These files exist on disk but are commented out in `mod.rs`:

- **`search_catalog.rs`**: Registry/dispatcher over generator families. Composes raw proposal generators only.
- **`search_mcts_distributed_coordinator.rs`**: The Distributed MCTS Coordinator. Schedules proposal jobs and collects evolved states for parallel candidate generation.
- **`search_mcts_distributed_worker.rs`**: The Distributed MCTS Worker component.
- **`search_mcts_unsat_ucb1.rs`**: Alternating-projection candidate tree using Upper Confidence Bounds (UCB1) properties to explore unsat resolution paths purely structurally.
- **`search_mcts_unsat_ucb1_adapter.rs`**: Action enum adapter `UnsatAction` (mapping `NumericRepair`, `StructuralLift`, etc.) for bridging actions directly into the UNSAT UCB1 loop searcher.
