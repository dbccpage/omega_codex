# Promotion verification

| Record | Checked result |
|---|---|
| [Observer completion](../../../../../../dag/derivations/cw_migration/evidence/lean_receipts/observer_completion_verification.json) | DER-10608. Lean checked 14 public theorems and four private helpers. The panel equivalence uses `propext` and `Quot.sound`. Each declaration's actual dependencies are recorded. |
| [Benchmark warrant](../../../../../../dag/derivations/cw_migration/evidence/lean_receipts/benchmark_warrant_verification.json) | DER-10609. All three general theorems have empty axiom lists. |
| [Finite scoring witnesses](../../../244_prescribed_self_scores_and_external_recovery/cand-05_scoring_examples.md) | The experiment imports both promoted modules. Its three-case scoring and grading fixtures compile in the experiment namespace. |
| [Single-turn fixture run](single_turn.json) | 27 synthetic cases. Wrong decisions for the checklist, source-checking competitor and warrant-audited evaluator were 21, 3 and 0. The record includes every case, split and verdict. |
| [Three-turn fixture run](multi_turn.json) | Eight synthetic CI trajectories. Wrong decisions were 5, 2 and 0. The audited evaluator matched eight outcomes and granted authority zero times. |
| [AST-07 configuration](ast07.json) | Prepared protocol, zero collected articles, cohort cap 100, minimum two annotators. The submitted and portable copies differ in their source links. |

[Native execution receipts](execution.json) contain commands, exit codes, UTC times, output digests, theorem-by-theorem Lean output and source hashes. The 20-test experiment wrapper reruns all 19 canonical institutional tests and adds one smoke test. The neighboring paper suite contains 25 tests. Its first run failed the Paper 011 replay under the sandbox. The full rerun passed with access to that check’s installed Lean toolchain. The two promoted modules used the repository pin, Lean 4.33.0. The DAG validator reports registration counts. The receipt lists the Rust suites that actually ran.

The integrated DAG contains 3,645 nodes and 8,220 edges on base `c60083738f8ac35ddf85a890563cd84e41aa1dfd`. The experiment overlay uses its original base `1e0b5a037f4ed38a1f7d59fb698a487315956c6f`. The gap inventory marks both new nodes as awaiting independent adversarial review.

## Lean and DAG replay

The [raw native output archive](native_stdout.zip) includes the Lean axiom reports, Rust test runs, DAG result and both benchmark replays. The execution receipt lists the SHA-256 of each archived output.

Run these commands from the repository root with the pinned toolchain and cached Rust dependencies.

```sh
lake build CognitiveWarfare.ObserverCompletion CognitiveWarfare.BenchmarkWarrant
lake env lean atlas/archive/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/lean4/ObserverCompletionModel.lean
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.ObserverCompletion --verify-receipt
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.BenchmarkWarrant --verify-receipt
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --test test_derivation_dag
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_dag_scope_counts --test test_tripartite_correspondence_audit
```

## Synthetic benchmark and protocol replay

The submitted producers differ from the versions on the PR base. The [nine-file Rust source overlay](rust_inputs.zip) and [per-file hash inventory](rust_inputs.json) preserve the submitted implementations, tests, wrapper and output driver. From the repository root, the following commands extract the base crate and the overlay into a temporary directory. Each `cargo run` prints the native output described by the corresponding JSON receipt.

```sh
replay_dir=$(mktemp -d)
git archive --format=tar -o "$replay_dir/base.tar" 1e0b5a037f4ed38a1f7d59fb698a487315956c6f code/cognitive_warfare
tar -xf "$replay_dir/base.tar" -C "$replay_dir"
unzip -oq atlas/archive/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/receipts/promotion/rust_inputs.zip -d "$replay_dir"
cd "$replay_dir"
cargo test --offline --locked --manifest-path experiments/institutional_dark_age/code/Cargo.toml --test institutional_dark_age
cargo run --quiet --offline --locked --manifest-path experiments/institutional_dark_age/code/Cargo.toml --example promotion_evidence -- single
cargo run --quiet --offline --locked --manifest-path experiments/institutional_dark_age/code/Cargo.toml --example promotion_evidence -- multi
cargo run --quiet --offline --locked --manifest-path experiments/institutional_dark_age/code/Cargo.toml --example promotion_evidence -- protocol
```

The [submitted Lean sources and locked protocol](submitted_sources.zip) preserve the exact reviewed edition. The [source inventory](submitted_sources.json) includes hashes for the earlier consolidated ledger, the intermediate revised paper and ledger, and each archived input. The revised institutional machine is queued for a second PR. Its transcript and honest-state terms are recorded with the [candidate decisions](../../docs/integration_candidates.md).
