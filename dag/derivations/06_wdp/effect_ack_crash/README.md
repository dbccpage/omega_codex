# Effect before durable acknowledgement

The replay reproduced an ambiguity in the effect journal and a repeat execution in the keyed request helper. Anomalon source revision is `c0ac0291be644635dec1797549cefd1d6b4a145f`. The replay compiled its unchanged `append_log.rs` and `record_log.rs`, with the four wire declarations for `UnixSeconds`, `Tier`, `EffectIntent` and `EffectOutcome` extracted verbatim from `execution_record.rs`. The driver wrote and synced a line in an independent local file. It signalled the chosen cut, and its parent terminated the process while it waited there. [Anomalon journal](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_replay/src/record_log.rs)

| Cut | Recorded effect writes | Recovery |
| --- | ---: | --- |
| Durable intent, no effect | 0 | `Orphan` |
| Durable intent, completed effect, no stored output | 1 | `Orphan`, with a journal segment and external head pin byte-identical to the no-effect run |
| Output stored, outcome absent | 1 | `RecoveredFromStore`, then `Completed` on the next recovery |
| Keyed request, completed effect, outcome absent | 1 before retry, 2 after | The previously pinned prefix reopens as complete. The first retry returns `Executed`. The next retry returns the newly acknowledged `Stored` row. |

For a single request and a non-idempotent effect, assume one serial recovery decision of hold or execute. Exactly once means the number of completed occurrences across the original attempt and recovery equals one. If the two cuts supply the same durable observation, every deterministic policy makes the same decision on both. Holding omits the effect in the first cut. Executing repeats it in the second. Trustworthy per-effect readback can distinguish the cuts and supplies a policy that achieves exactly one in this model.

The proof concerns one local process crash and the declared recovery observation. Power loss, simultaneous workers, and provider delivery are outside the exercised scope. A durable output or trustworthy external readback supplies additional evidence. The keyed replay exercised the production journal helper directly, with no HTTP layer or production side effects.

## Checks

```powershell
lake env lean fm/lean/WitnessedDifference/EffectAckCrash.lean
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.EffectAckCrash --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_effect_ack_crash
```

The three Lean theorems are axiom-free. The Rust test enumerates both deterministic decisions, then checks the decision when the prior effect count is known. [Lean receipt](evidence/lean_receipts/effect_ack_crash.json) · [Rust receipt](evidence/rust_verification.json)

## Reproduce the process replay

Copy [the harness](replay_harness.rs) to `src/main.rs` of an isolated directory. Copy [the manifest](replay_cargo.toml) and [the lockfile](replay_cargo.lock) there as `Cargo.toml` and `Cargo.lock`. Use `git archive` at the pinned Anomalon revision to extract only the three paths listed in [the replay record](evidence/replay.json), preserving their relative paths. Create `src/execution_record.rs` using the four wire declarations above, including their derive and serde attributes. Add `use serde::{Deserialize, Serialize}; use serde_json::Value;` to that file. Run `cargo run --offline --locked --manifest-path Cargo.toml -- PATH` with a fresh destination outside either checkout.
