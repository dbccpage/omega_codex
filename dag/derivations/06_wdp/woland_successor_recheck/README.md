# DER-369 · Woland successor recheck verdict

Fix an admitted, current Woland acceptance successor and an original replayed recheck. Before the successor has a replayed recheck, the verdict stays OPEN_RESIDUAL with CURRENT_ACCEPTANCE_UNCHECKED. The latest successor recheck controls the verdict regardless of the original exit: blocked gives LAST_RECHECK_BLOCKED, a binding mismatch gives CHECK_BINDING_MISMATCH, and a differing final manifest gives CHECK_NOT_ON_FINAL_CANDIDATE. A completed, correctly bound successor recheck on the final manifest gives CHECK_PASSED at exit zero and CHECK_FAILED otherwise. Six Lean theorems have no axiom dependencies. Seven Rust tests cover both original exits in each case.

The finite model takes the original and any successor recheck as already validated replay pairs. The successor is current, the producer exists, and the host has the final manifest. The source selects the newest qualifying pair and checks staleness, blocked status, receipt binding, and manifest equality in that order. Lean models binding equality as a Boolean. Rust compares concrete checker, command, task, and source fields and finite manifests. The fixture checks verdict class and reason. The field name for a binding mismatch and the admission and replay validators remain outside this slice. AuthorityEffect: None.

[DER-368](../woland_acceptance_successor/README.md) covers the interval before that new check. [Pinned verdict rule](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine_woland/use_cases/teamwork/verdict.py#L66) · [Pinned successor fixture](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine_woland/tests/test_teamwork_verdict.py#L206)

Replay the [Lean receipt](evidence/lean_receipts/woland_successor_recheck_verification.json) and [Rust run](evidence/rust_verification.json) from the repository root.

    cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.WolandSuccessorRecheck --verify-receipt
    cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_woland_successor_recheck
