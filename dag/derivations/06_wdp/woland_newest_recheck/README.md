# DER-370 · Woland newest replay pair across successors

In a finite chronological Woland history with admitted continuation markers, replay at index i sees precisely the earlier observations and the markers effective at or before i. A pair is eligible when its observation carries a check or is blocked and the replayed action is a recheck with the same action ID. The selector returns the newest eligible pair, or none if every pair is ineligible. Later continuation markers leave earlier replay unchanged. A blocked eligible pair outranks any older completed check. The result concerns replay-pair selection; receipt binding and verdict evaluation follow selection.

The source scans observations in reverse chronological order and replays the requested action with the strict earlier observation prefix and all continuation markers whose activation index is at most the candidate index. The theorem holds for any finite list and any supplied deterministic replay function. The model supplies continuation admission and replay semantics as inputs. Rust checks an original acceptance and two successors, including activation at equality, a future marker, ineligible observations, a blocked latest pair, and an empty eligible set. No live Woland run is part of the receipt. AuthorityEffect: None.

The selector supplies the replay pair used in the [successor verdict model](../woland_successor_recheck/README.md). [Pinned source](https://github.com/dbccpage/anomalon/blob/063b897e8bd41368c808b0ea7af3033c87079144/omega_engine_woland/use_cases/teamwork/verdict.py#L59)

Two Lean theorems are axiom-free and the other five use only propext. Replay the [Lean receipt](evidence/lean_receipts/woland_newest_recheck_verification.json) and the [Rust run](evidence/rust_verification.json) from the repository root.

    cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.WolandNewestRecheck --verify-receipt
    cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_woland_newest_recheck
