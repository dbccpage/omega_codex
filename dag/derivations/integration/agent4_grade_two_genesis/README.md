# Twenty Grade 2 Genesis derivations

The [worksheet](manifest.tsv) gives the original OWE ID, proof owner, exact scope, Lean declarations and source files for each result. All twenty rows were open on the Agent 4 worksheet. Each owner points back to its original obligation. OWE-4917 and OWE-4974 share two Horizon declarations. Their other conclusions have separate proofs.

For nineteen rows, the [Lean module](../../../../fm/lean/Derivations/Reasoning/AgentFour/GenesisResults.lean) checks the archived declarations at their original types, including all hypotheses and implicit parameters. Its scoped Lake project reads the existing 19L57G1 files directly. The baseline is Omega commit `635100b547291765398a94c1ed299780575a0520`. The [kernel receipt](GenesisResults.json) binds the proof module, Lake configuration and imported sources by SHA-256.

The receipt covers 83 declarations. Of these, 22 are axiom-free, three use propositional extensionality alone, one uses quotient soundness alone and 57 use both. The following four proofs address points where a single source theorem would leave part of an obligation open.

- **OWE-4926** proves the one-token invariant by induction on histories of arbitrary finite length in the three non-reifying modes. Every admission must use the same token.
- **OWE-4934** reconstructs the four entries of the [lift checklist](../../../../lean4/Tfqm/PregenesisLiftChecklist.lean) directly over `Fin 4`. The first three entries cost 4, 3 and 5 and fail to repair. The last costs 1 and repairs. Stopping at three therefore misses both the repair and the minimum.
- **OWE-4971** applies the simulation law to the first admitted occurrence. Together with genesis preservation this excludes every constant map from the full controller to the no-refusal controller. The archived theorem separately excludes maps constant at a halted state for any controller pair. The two distinct strict maps between the named controllers agree on every genesis-reachable state.
- **OWE-4972** characterizes the two named repair traces by three enable bits. Funding followed by adding a column clears the initially unfunded obstruction. Refining a column clears the unlicensed obstruction. Both succeed exactly when funding, addition and refinement are enabled. The seven other bits are arbitrary, giving 128 of the 1,024 descriptors.

Lean rejected four changes to the checked examples: tying a prefix cost with the tail, moving the only repair into the inspected prefix, replacing the first admitted occurrence by an inert refusal, and dropping the funding event from the column-addition repair.

From the repository root, use the pinned Lean and Rust toolchains to replay the module, its axiom census and the DAG registration.

```sh
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.AgentFour.GenesisResults --verify-receipt
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
```
