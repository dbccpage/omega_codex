# Stage 28 · Majorana parity and pairing

TFQM’s 46 Majorana records connect finite parity schedules, syndrome recovery and pairing calculations to the terms required for physical claims. The graph extract preserves each record’s UUID and obligation, its corresponding node, and the complete input and output lists of all 47 routes touching the stage. Eleven route endpoints belong to other stages. One outgoing route supplies an input to the open physical-satisfiability question. [Stage graph and evidence map](../integration/tfqm/stage_28_majorana.json) · [Paper](../../../atlas/archive/papers/core/majorana/the_majorana_problem.md) · [Claim ledger](../../../atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md)

The source graph classifies twelve nodes as definitions, five as Lean-proved, four as prose-proved, ten as computationally checked, two as conditional and three as imported assumptions. Ten remain open. In particular, the sign-pairing theorem takes a natural weight and two integer signs whose sum is zero and proves that their weighted sum is zero. A global pairing on a physical configuration space requires further evidence. The historical replay reports `propext` for this theorem. [Pairing record](tfq_1175_maj_gin_involution_pair_cancel.md) · [Archived proof](../../../atlas/archive/papers/core/majorana/lean4/MajoranaGinCore.lean)

## Evidence transferred

| Evidence | What was checked |
|---|---|
| Lean | All seven cited modules match the source SHA-256 in six TFQM replay receipts. Those JSON receipts give named axiom lists for 90 of 99 citation occurrences. |
| Archived axiom report | The separate text report lists empty axiom sets for four additional cited theorems on binary weight, boundary decoupling, disjoint pairs and Ising dimension. The five remaining citations name definitions or types. |
| Rust | Nine of ten cited Rust source or fixture files match blobs already imported into Omega. The syndrome-readout integration test is available at the TFQM pin. The map records each path and blob. |

The paper’s ledger retains the original labels for all 48 TFQ links. The destinations now resolve to their matching records in this stage or at the pinned source. Source-graph classifications and historical checks are preserved at TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`. This transfer verified source bytes and references without running Lean, the Rust suites or the Python checkers. [Archived axiom report](../../../atlas/archive/papers/core/majorana/lean4/axiom_report.txt) · [Syndrome-readout test](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/code/rust/tests/majorana_syndrome_readout.rs) · [Pinned TFQM graph](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivation_dag.json)
