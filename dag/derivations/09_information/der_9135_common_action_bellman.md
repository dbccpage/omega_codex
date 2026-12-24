# DER-9135 · Common-action Bellman certificate and Rust replay

[Atlas claim](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9135) · [DAG](../../derivation_dag.json) · [DER-117 and its three-way fixture](der_117_action_sufficiency_helly2_act1_id11.md) · [DER-340 and finite priced observation](../03_finite_obstruction/der_340_priced_observation.md).

DER-117 supplies the common-action terminal condition and compares two objectives on the same three situations. DER-340 establishes a Bellman optimum for recovering a specified answer. This slice uses a common-action terminal condition. It compares the existing Codex solver with Anomalon's certificate producer and verifier on identical finite tables.

## Assumptions and their bindings

| Assumption | Lean binding | Executed Rust binding |
| --- | --- | --- |
| The remaining possibilities and the admissible actions at each possibility are supplied. A plan may stop if one action is admissible for every remaining possibility. Dispatch authority is separate. | `Model.worlds`, `Model.permitted`, `Model.common`, `SolvesWithin.stop` | `Request.states` and `permitted_actions`. The reference uses nonempty masks and checks `authority_effect = "None"`. |
| Each observation is deterministic and preserves the underlying situation. Its nonempty outcome classes either contain just the original residual family as a single child, or give at least two strict subfamilies. | `Model.children` and `Model.progress` over a natural rank, supplied as a premise. | The declared outcome table is restricted to each mask. The verifier reconstructs the child masks. A proper submask has smaller integer index. |
| An observation is charged along the path taken, with no charge for an action at a leaf. Correctness is required on every possible outcome. The objective is the smallest worst-case sum of charges. | `Model.price`, `SolvesWithin.query`, `worst`, `readValue`. The additive cost convention is `S5_additive_cost_target` from OWE-03. | The compared tables have positive integer prices. The reference checks the maximum of child values plus the read price. |
| A candidate row chooses a common action, a splitting observation, or impossibility. Every splitting observation with finite child values participates in the minimum. | `ExactRows.choice`, `common_zero`, `least`. | The reference verifier checks all nonempty rows, the empty-mask sentinel, lexicographic ties, request digest, status, and authority field. |
| Lean's core host checks the proof. The Rust bridge uses the same finite tables in both Rust solvers. | `S0_lean_core_host` from OWE-01. The theorem reasons about a supplied row table. | The adapter changes field names and restricts the model, action, and outcome columns by mask. The same state order and prices are retained. |

[Lean source](../../../fm/lean/Math/WitnessedDifference/CommonActionBellman.lean) · [Lean receipt](evidence/lean_receipts/common_action_bellman_verification.json) · [Codex minimax solver](../../../code/rust/checks/checks_g06/acquisition_minimax.rs) · [Rust comparison](../../../code/rust/tools/der117_bridge/main.rs).

## Derivation

1. `worst_fits` proves that the worst child value fits a budget exactly when each child does. `read_value_fits` accounts for paying the read price first. This turns the numerical checks in `ExactRows` into local budget rules via `exact_rows_checked`.
2. `any_plan_bounds_row` uses induction on feasible plans. Stopping gives a zero upper bound. A splitting read gives an upper bound by the local minimum condition. A read with the original family as its only child costs a nonnegative amount and gives the same information, so its child already bounds the row.
3. `checked_row_constructs_plan` follows the selected stop or read, using induction on residual rank. The justified read branches strictly decrease rank. These two directions give `bellman_certificate`: a checked row fits a given budget exactly when a finite plan fits it. `checked_row_exact_minimum` and `checked_row_none_iff` give the optimality and impossibility cases.
4. `ThreeWay.table_exact` checks the seven nonempty residual rows of DER-117's three-way fixture. `ThreeWay.minimum_one` applies the generic result to the full mask. The Lean output and the Rust certificate agree in mask order on `0:a0;0:a1;0:a1;0:a0;0:a0;0:a2;1:t1`, with `a0`, `a1`, and `a2` denoting `a`, `b`, and `c`. The fixture's separately computed identification cost of 11 is a Codex-only check.

The generic proof uses the supplied rank and partition interface. Six of the eleven declarations depend on `propext` alone and five also depend on `Quot.sound`. The Rust verifier constructs the partitions from its input and compares values and lexicographic choices. Serialization, source hashing, the empty-mask sentinel, and Rust-to-Lean translation for arbitrary inputs are outside the Lean theorem. A positive optimum above budget is distinct from a missing optimum. Neither produces permission to perform an action.

## Native comparison

The Rust bridge compiles the unchanged Anomalon source from checkout revision `a3303b18e23ca76ee95bdb864c8292b19657eda5` at `omega_engine/crates_rs/omega_wdp/src/action_observation.rs`. Git blob `587c81c931859f5b9575a49fa1fbaf62822661ce` has SHA-256 `4eed0c3c962706d4771914c65450e4ab5f89434a61f8699a743831ddbdf0378f`. The isolated manifest verifies the bytes before staging them in Cargo's output directory. The reference repository is read only and the pinned source is supplied at replay time. [Build source binding](../../../code/rust/tools/der117_bridge/build.rs) · [Replay manifest](../../../code/rust/tools/der117_bridge/Cargo.toml).

For each request the reference produces and verifies its full certificate. Codex solves the same table restricted to every nonempty mask. The comparison checks each optimum, selected read, and terminal action. At the full mask it also replays the Codex policy or verifies its indistinguishability witness and checks the reference budget status.

| Corpus | Requests | Nonempty rows compared |
| --- | ---: | ---: |
| Three situations, all subsets of two actions, all pairs of binary outcome columns, three price pairs | 12,288 | 86,016 |
| Four situations, singleton actions, all ordered triples of binary outcome columns priced 1, 2 and 3 | 4,096 | 61,440 |
| Three-way fixture at two budgets, three-way fixture without instruments, and a three-outcome read | 4 | 28 |
| Total | 16,388 | 147,484 |

All comparisons agreed. The reference verifier rejected eight changes to the named certificate covering value, selected read, terminal action, empty row, row coverage, request digest, budget status, and authority field. A modified reference source file was refused by the build-time hash check. The receipt preserves the four named inputs with all of their certificate rows. [Rust replay](der_9135/evidence/rust_replay.json).

Run from the Codex root with the environment variable pointing at the exact Anomalon source file.

```text
lake env lean fm/lean/Math/WitnessedDifference/CommonActionBellman.lean
cargo test --offline --locked --manifest-path code/rust/tools/der117_bridge/Cargo.toml
cargo run --offline --locked --manifest-path code/rust/tools/der117_bridge/Cargo.toml
```

Set `OMEGA_ANOMALON_ACTION_OBSERVATION` before the Cargo commands. The root DAG runner's registered Rust target is the standalone Codex minimax check, `check_acquisition_minimax`. The pinned external comparison uses the separate manifest shown above. The direct Lean command checks this module with the pinned toolchain while the root Lake manifest and existing receipt hashes remain stable.
