# DER-372 · Woland first mismatched binding field

Woland reports the first mismatched binding field. Current acceptance uses CHECKER_ID, COMMAND, SOURCE in that order, comparing an absent source as the empty string. Receipt binding uses CHECKER_ID, COMMAND, INITIAL_TASK, SOURCE in that order, and checks source only when the action binds a nonempty source. Each returned field differs and every earlier applicable field agrees. No mismatch is returned exactly when all applicable comparisons agree.

Checker and task IDs are abstract tokens. Commands are compared as ordered lists. A receipt with a missing or empty source mismatches a bound nonempty action source. A supplied receipt source is ignored when the action source is unbound. This slice refines the diagnostic step of [DER-371](../woland_selected_recheck_verdict/README.md). It assumes replay has already supplied the bindings. AuthorityEffect: None. [Acceptance rule](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine_woland/use_cases/teamwork/verdict.py#L111) · [Receipt rule](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine_woland/use_cases/teamwork/verdict.py#L84)

All six Lean theorems use only propext. Rust checks all 128 combinations for each diagnostic and six additional source-rule assertions. Replay the [Lean receipt](evidence/lean_receipts/woland_first_binding_mismatch_verification.json) and the [Rust run](evidence/rust_verification.json) from the repository root.

    cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.WolandFirstBindingMismatch --verify-receipt
    cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_woland_first_binding_mismatch
