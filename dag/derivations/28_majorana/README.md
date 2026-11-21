# Stage 28 · Majorana parity and pairing

TFQM’s 46 Majorana records connect finite parity schedules, syndrome recovery and pairing calculations to the terms required for physical claims. The graph extract preserves each record’s UUID and obligation, its corresponding node, and the complete input and output lists of all 47 routes touching the stage. Eleven route endpoints belong to other stages. One outgoing route supplies an input to the open physical-satisfiability question. [Stage graph and evidence map](../integration/tfqm/stage_28_majorana.rust-workspace.json) · [Paper](../../../atlas/archive/papers/core/majorana/the_majorana_problem.md) · [Claim ledger](../../../atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md)

The source graph classifies twelve nodes as definitions, five as Lean-proved, four as prose-proved, ten as computationally checked, two as conditional and three as imported assumptions. Ten remain open. In particular, the sign-pairing theorem takes a natural weight and two integer signs whose sum is zero and proves that their weighted sum is zero. A global pairing on a physical configuration space requires further evidence. The historical replay reports `propext` for this theorem. [Pairing record](tfq_1175_maj_gin_involution_pair_cancel.md) · [Archived proof](../../../atlas/archive/papers/core/majorana/lean4/MajoranaGinCore.lean)

## Evidence transferred

| Evidence | What was checked |
|---|---|
| Lean | All seven cited modules match the source SHA-256 in six TFQM replay receipts. Those JSON receipts give named axiom lists for 90 of 99 citation occurrences. |
| Archived axiom report | The separate text report lists empty axiom sets for four additional cited theorems on binary weight, boundary decoupling, disjoint pairs and Ising dimension. The five remaining citations name definitions or types. |
| Rust | All ten cited Rust files now have byte-identical Omega copies. Nine arrived in the engine import. The tenth is the syndrome-readout integration test, which runs in the package below. |

The paper’s ledger retains the original labels for all 48 TFQ links. The destinations now resolve to their matching records in this stage or at the pinned source. Source-graph classifications and historical Lean evidence are bound to TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`. [Archived axiom report](../../../atlas/archive/papers/core/majorana/lean4/axiom_report.txt) · [Pinned TFQM graph](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivation_dag.json)

## Rust replay

Run the following from the Omega repository root. Cargo uses the existing engine sources, the test package’s own lockfile and one build job.

```powershell
cargo test --offline --locked --jobs 1 --manifest-path code/rust/tests/tfqm_majorana/Cargo.toml -- --test-threads=1
```

The TFQM test checks the four-vertex, eight-edge torus. The row and column representatives have the same zero syndrome and belong to different cohomology classes. It also checks a coboundary, an open single-edge obstruction, and class-space dimension two. The test and its historical companion retain their source bytes. [Readout test](../../../code/rust/tests/tfqm_majorana/majorana_syndrome_readout.rs)

The 15 Anomalon tests exercise finite Fock-space matrices, Kitaev chains, braid and fusion identities, and the retracted tetron carrier. The port changes crate names to match Omega’s imported libraries. All 16 tests passed in the offline package run. The algebra tests are copyright 2026 Jeremy H. Carroll and use the PolyForm Noncommercial License 1.0.0. [Ported suite](../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs) · [Anomalon source](https://github.com/dbccpage/anomalon/blob/f5c0b4c52e1c809aa97f8998efbc88df8fbebab2/omega_engine/crates_rs/tests/omega_majorana/majorana_parity_algebra.rs) · [License and required notice](../../../code/rust/src/tfqm_import/engine/LICENSE)
