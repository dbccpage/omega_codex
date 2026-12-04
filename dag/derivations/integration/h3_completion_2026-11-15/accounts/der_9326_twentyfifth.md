# DER-9326

Map, record, and rename on one integer table. The entries are the fixture `blindThree` in `fm/lean/Math/WitnessedDifference/TriangleBlindness.lean`. `Blind3` is that blindness predicate cut to the six ordered triples on terms 0, 1, and 2. The zero-loop rank `C(n - 1, 2)` stays the finite account on DER-9302, clause witnessed-by-existing, not a new theorem. The Rust test calls `cone_rank` and `pair_count`. It does not build a second rank.

full_recovery_honest: no

Equality with Phi_1 stays OWE-37. That open admission is not required for Map, Record, or Rename. This node does not mark the seed full on that equality.

Source pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.

Lean module: `fm/lean/WitnessedDifference/H3DischargeTwentyfifth.lean`.
Namespace: `WitnessedDifference.H3DischargeTwentyfifth`.
No imports. `autoImplicit` is false. The equality kept open above is not named in the Lean file.

Theorems:

- `map_renames_entry`
- `record_triple`
- `rename_keeps_blind`

Clauses:

- Map: `map_renames_entry`. The swap of names 0 and 1 sends the entry at `(0, 2)` to the renamed entry, and that entry is 1.
- Record: `record_triple`. The record is the triple `(1, 1, -1)` of the three stored pair entries.
- Rename: `rename_keeps_blind`. `Blind3` holds for the table and for the table after that swap.
- Rank: witnessed-by-existing DER-9302. For `n` from 2 through 6 the integration test calls `cone_rank(n)`, `cone_row_count(n)`, and `pair_count`. `pair_count(n)` matches `n * (n - 1) / 2`. `cone_rank(n)` matches `pair_count(n - 1)`. `cone_rank(n) + (n - 1)` matches `pair_count(n)`, which is the comparison with `n * (n - 1) / 2`.

Open clauses:

- Equality with Phi_1, OWE-37. Not required for the three clauses above.
- General-table blindness and cone deciding sets stay on DER-98. This node checks one table.
- The rank is not open as a missing account; it remains DER-9302.

Axioms: none. Each of the three theorems depends on no axioms. No declared axiom. No `sorry`.

One new lower bound is stated: for every integer gauge, the cost on this table is at least 5 (task: fewest changes with nothing filled; comparison class: every integer gauge on the three terms; cost measure: 3 plus the shifted absolute sum over all nine entries). The rank lower bound remains DER-9302, which already names its task, its comparison class, and its cost measure.

Checks: Lean 4.33.0 exit 0 on the module. The integration test calls `checks_g10::h3_accounts` and `checks_g10::h3_close_twentyfifth`, and its harness exited 0 (2 passed). `code/rust/checks/checks_g10/src/h3_discharge_twentyfifth.rs` uses `crate::h3_close_twentyfifth` and `crate::h3_accounts`. It is not mounted in `lib.rs`, and `rustc` was not run on that file. `cargo`, `lake`, and `git` were not run.

Rust:

- `code/rust/checks/checks_g10/src/h3_discharge_twentyfifth.rs`
- `code/rust/checks/checks_g10/tests/h3_discharge_twentyfifth.rs`

## Close

The seed row is recovery=partial. On this table nothing is filled, so the pinned cost is the twenty-third cost `3 + min_g Σ |e(x, y) + g x - g y|` over all nine ordered pairs (`cost25_embed_iff`, `cost3_iff_min`). It is 5: `witness_cost` gives 5 at the gauge (0, 0, 1), `raw_cost` gives 7 at gauge zero, and `cost_lower_bound` uses the gauge-invariant pair sums `e(0,1) + e(1,0) = 1` and `e(1,2) + e(2,1) = -1`. The earlier 6 is `recordProjection`, 3 plus the absolute record triple; it is not the pinned cost. The zero-loop rank stays DER-9302. Equality with Phi_1 stays OWE-37.
