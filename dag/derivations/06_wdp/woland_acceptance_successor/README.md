# DER-368 · Woland acceptance-successor verdict refinement

Fix a completed, correctly bound, exit-zero host recheck as the last recheck. An admitted successor keeps the checker and prior source paths, binds the parent state, and changes the command and source ID. Across the four combinations of current acceptance and final manifest, CHECK_PASSED holds exactly when the original acceptance remains current and the checked manifest remains final. The successor gives OPEN_RESIDUAL with CURRENT_ACCEPTANCE_UNCHECKED and mismatch COMMAND, even when the final manifest also differs. Either comparison alone loses a verdict distinction. All four Lean theorems have empty axiom dependencies. Rust checks all four combinations.

Keep the last recheck, task binding, and host custody fixed. The pinned fixture supplies one admitted successor. The Woland rule checks acceptance before comparing manifests, and compares command before source when the checker matches. [Verdict rule](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine_woland/use_cases/teamwork/verdict.py#L111) · [Admission rule](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine_woland/use_cases/teamwork/brief.py#L1272) · [Successor fixture](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine_woland/tests/test_teamwork_verdict.py#L192)

| Effective acceptance | Checked manifest remains final | Verdict |
| --- | --- | --- |
| Original | Yes | `CHECK_PASSED` |
| Original | No | `OPEN_RESIDUAL / CHECK_NOT_ON_FINAL_CANDIDATE` |
| Successor | Yes | `OPEN_RESIDUAL / CURRENT_ACCEPTANCE_UNCHECKED`, mismatch `COMMAND` |
| Successor | No | `OPEN_RESIDUAL / CURRENT_ACCEPTANCE_UNCHECKED`, mismatch `COMMAND` |

This slice extends the finite manifest model from [DER-367](../woland_final_candidate/README.md). It ends before a new recheck under the successor. Live continuation admission and run replay remain outside the fixture. AuthorityEffect: None.

Replay the [Lean receipt](evidence/lean_receipts/woland_acceptance_successor_verification.json) and the [Rust run](evidence/rust_verification.json) from the repository root.

    cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.WolandAcceptanceSuccessor --verify-receipt
    cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_woland_acceptance_successor
