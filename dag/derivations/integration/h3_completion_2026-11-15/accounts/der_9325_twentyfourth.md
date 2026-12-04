# DER-9325

Filled-mark map, record, rename, and swap on one finite list of marks. Reading C-I3 stays the finite account on DER-9302, clause witnessed-by-existing, not a theorem in this node. Filled-mark cost and told-iff stay on DER-148 and are not restated.

full_recovery_honest: no

The seed row is recovery=partial. OWE-5021 records the open Swap remainder.

Source pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.

Lean module: `fm/lean/WitnessedDifference/H3DischargeTwentyfourth.lean`.
Namespace: `WitnessedDifference.H3DischargeTwentyfourth`.
No imports. `autoImplicit` is false.

Theorems:

- `map_one_swap`
- `record_two_filled`
- `rename_keeps_count`
- `swap_twice_id`
- `swap_keeps_balance_bit`

Clauses:

- Map: `map_one_swap`. The swap of names 0 and 1 sends the filled mark at term 0 onto the renamed mark.
- Record: `record_two_filled`. The loop state and the pair state both record `(2, 1, 0)`. On the loop state neither term balances. On the pair state both terms balance. That is the pin record: one triple, and the balance bits are not the same.
- Rename: `rename_keeps_count`. Under that swap the list length stays 2 and the filled count stays 1.
- Swap: open. `swap_twice_id` and `swap_keeps_balance_bit` swap term names 0 and 1; they are renaming examples. The pin's `FSt.swap` exchanges relations `r` and `s` and keeps the filled terms, so on marks `[true, false]` with no atoms it leaves `[true, false]` where `swapHead` gives `[false, true]`. Relation exchange, its balance theorem at the same index, and the change, cost and reachability symmetries of `lean4_core/Twentyfourth/Swap.lean` stay open on OWE-5021.
- C-I3: witnessed-by-existing DER-9302.

Open clauses: Swap. None for Map, Record, or Rename. C-I3 is not open; it is the existing DER-9302 account. Filled-mark cost and told-iff are not clauses of this node.

Axioms: `propext` on each of the five theorems. No declared axiom. No `sorry`.

Checks: Lean 4.33.0 exit 0 on the module. The std-only Rust file was compiled with `rustc --test` and its harness exited 0 (1 passed). The integration test calls `checks_g10::h3_accounts` and its harness exited 0 (1 passed). `cargo`, `lake`, and `git` were not run.

Rust:

- `code/rust/checks/checks_g10/src/h3_discharge_twentyfourth.rs`
- `code/rust/checks/checks_g10/tests/h3_discharge_twentyfourth.rs`

No new lower bound is stated.
