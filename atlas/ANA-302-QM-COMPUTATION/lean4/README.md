# Quantum Computing Lean 4 Package

**AuthorityEffect:** None.

This package is the Lean home of the finite checks in [paper.md](../paper.md). It is Init-only Core Lean `v4.35.0` with no Mathlib. From this directory:

```powershell
lake build QuantumComputingPaper
```

The public modules import [HadamardGate](../../../../../fm/lean/Aleph/HadamardGate.lean), [UniqueMarkQuery](../../../../../fm/lean/Aleph/UniqueMarkQuery.lean) and [UnorderedPairs](../../../../../fm/lean/Aleph/UnorderedPairs.lean) from the repository checkout. The modules are Track A reconstructions under the Omega Codex external-library intake policy ([external_lean_sources.md](../../../../../atlas/000-ATLAS-DAG/external_lean_sources.md)):

- **[HadamardGate.lean](HadamardGate.lean)** — the one integer gate `K = ((1, 1), (1, -1))` of the paper, reconstructed from the blueprint `fm/lean/External/LeanQuantum-main` (inQWIRE/LeanQuantum, MIT; `Quantumlib/Data/Gate/Basic.lean` `hadamard`, `Quantumlib/Computation.lean` Pauli lemmas). Records `K (1, 0) = (1, 1)`, `Kᵀ K = 2I`, `K X K = 2Z`, the unnormalized Gram, and the cleared Born pairs of the image and the zero state. Scope difference: the blueprint's `sqrt 2 ⁻¹` normalization is not reconstructed.
- **[UniqueMarkQuery.lean](UniqueMarkQuery.lean)** — the miss-only unique-mark search of `code/qc_computation.py` (`some_strategy_works`), size-abstracted to the candidate count. `searchWins_matches_counting_criterion` proves the recursion agrees with the counting criterion `budget ≥ n - 1` for every domain size `n ≥ 1` and every budget, removing the Python enumeration ceiling inside the module. The six recorded enumeration rows and the `n = 4` budget split are closed instances.
- **[UnorderedPairs.lean](UnorderedPairs.lean)** — the terminal-pair count `M (M - 1) / 2` with the recorded values 6, 3, 0 at `M = 4, 3, 1` and the general positivity theorem for every `M ≥ 2`.

No Mathlib. No `sorry`. No `admit`. No custom axiom. No `Classical.choice` in the gate and query modules; the all-n query theorem uses `propext` and `Quot.sound`. No `native_decide`. A finite check is a finite check: nothing here closes a node of `atlas/ANA-302-QM-COMPUTATION/dag/qc_limits_and_classical_solvers_dag.json` or states a `P` versus `NP` separation.
