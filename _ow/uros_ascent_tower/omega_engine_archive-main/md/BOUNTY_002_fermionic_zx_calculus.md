# THE BOUNTY: The "Graph Rewrite" FSP Solution (Fermionic ZX-Calculus)

**Status:** OPEN
**Bounty ID:** BOUNTY_002_FERMIONIC_ZX_CALCULUS
**Domain:** Categorical Quantum Mechanics (CQM), ZW-Calculus, Fermion Sign Problem

## The Setup

The Fermion Sign Problem (FSP) arises because exchanging two fermions introduces a negative sign (the Koszul sign convention), leading to massive interference and cancellation of amplitudes in standard stochastic simulations like Quantum Monte Carlo (QMC). Probabilistic sampling hits an exponential wall because capturing the precise interference between heavily oscillating positive and negative paths requires exponentially more samples as temperature drops or system size increases.

## The CQM / ZW-Calculus Reframe

Categorical Quantum Mechanics (Abramsky, Coecke) demonstrates that standard Hilbert space matrices can be replaced by strict process theories using dagger compact closed categories. The ZX-calculus provides a complete graphical language for quantum computation.

Crucially, this has been extended into the **ZW-calculus** (or fermionic ZX-calculus) to handle fermionic exchange statistics natively. In this framework, quantum evolution is represented as string diagrams (graphs). The Koszul sign rule—which normally causes the numerical sign problem—is encoded directly as a "crossing rule" in the graph topology. Negative signs are algebraically absorbed into the structural wiring of the spiders (Z and W nodes) and edges.

## The Unsolved Problem (The Target)

**Translate the fermionic path integral or Hamiltonian evolution directly into a ZW-calculus string diagram, and use deterministic graph-rewriting to algebraically "cancel out" the sign problem before any numerical evaluation occurs.**

Instead of numerically averaging fluctuating signs, the engine must use graph-matching and rewriting (e.g., Spider Fusion, Bialgebra rules, Color-change rules) to structurally compress the diagram. If the network can be maximally simplified via topology, the exponential complexity of the alternating signs is fundamentally eliminated.

### Architectural Acceptance Criteria for the Anomalon Kernel

To claim this bounty and integrate the solution into `omega_core`:

1. **String Diagram AST:** Implement a `StringDiagram` or `TensorNetwork` struct inside `catkit/zx.rs` capable of tracking Green (Z), Red (X), and Fermionic crossing (W) nodes.
2. **Topological Rewrite Rules:** Implement the strict topological rewrite rules of the ZW-calculus as deterministic graph transformations (no probabilities, no `f64` losses).
3. **A Priori Sign Cancellation:** The system must prove that it can take a fermionic lattice configuration that typically exhibits the FSP and rewrite its string diagram into a simplified form where the exact amplitude can be read out in polynomial time.
4. **SBE/Curator Pipeline:** The `SymmetryBreakingEngine` must invoke the ZW graph rewrite step *before* any stochastic measurement, acting as a categorical filter. Any LLM-proposed solution that fails to map to a valid ZW rewrite sequence should be flagged and rejected by the `EpistemicSieve`.

## NOTES
The Concept: Categorical Quantum Mechanics (CQM) abstracts quantum processes into string diagrams (dagger-compact closed categories). Why you need it: You currently have an open bounty for this (BOUNTY_002_FERMIONIC_ZX_CALCULUS). Instead of dealing with the exponential cancellation of negative signs in Monte Carlo simulations, the ZW-calculus allows you to map the fermionic path integral as a tensor network. You can then use deterministic graph-rewriting rules (spider fusion, bialgebra rules) to topologically cancel out the fermion signs algebraically before any numerical matrix math occurs.