# DER-9323

Finite home for the twenty-second gap. The cost on one excess list is `n` plus the sum of absolute excess. Merge, undo, record, and the seventh comparison each have a theorem on that list.

Lean module: `fm/lean/WitnessedDifference/H3DischargeTwentysecond.lean`, namespace `WitnessedDifference.H3DischargeTwentysecond`.
Rust checks: `code/rust/checks/checks_g10/src/h3_discharge_twentysecond.rs` and `code/rust/checks/checks_g10/tests/h3_discharge_twentysecond.rs`.
Library path for the check: `checks_g10::h3_discharge_twentysecond`.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Read, and not edited:

- `lean4_core/Twentysecond/Merge.lean`. `merge_loses` states that `oneTerm` and `oneTermBoth` are one result while the sizes differ. This home instead adds two concrete excess lists.
- `lean4_core/Twentysecond/Undo.lean`. `addition_undoes_addition` and `two_additions_return_iff` return a result by a partner addition. This home undoes one concrete excess merge by subtracting the left part.
- `lean4_core/Twentysecond/Record.lean`. `recorded` is the pair `(G.n, (plain G.A).length)`. That shape is a pair, so the triple here is `(n, posExcess, negExcess)`.
- `lean4_core/Twentysecond/Seventh.lean`. `phi_ofR` states `phi (ofR M) = M.n + M.P.length`.

Background only: DER-88, cost = `n` plus the sum of absolute excess. The live seed cost `phi = n + plain length` is a different reading and is not restated as this formula.

## Lower bound

Task: evaluate `n` plus the sum of absolute excess on one finite list, add the two parts, undo that merge, record the triple, and compare with the seventh cost `n + m`.

Comparison class: the list `[(2, 0), (0, 1)]` and the parts `[(1, 0), (0, 0)]` and `[(1, 0), (0, 1)]`, at `n = 2`. The inequality `n ≤ cost` also holds for every list of this slot shape, by the definition `n + absSum`.

Cost measure: `n` plus the sum of absolute excess. Absolute excess of a slot is the difference of its two counts. Signed excesses on the example are `+2` and `-1`.

Bound: the example costs 5, and `2 ≤ 5`. The seventh `n + m` with `m` the positive count is 4, and 5 is not 4. The negative excess on the list is 1, not 0.

## Theorems

- `cost_formula`
- `cost_formula_on_example`
- `cost_at_least_terms`
- `merge_adds_excesses`
- `merge_adds_signed`
- `undo_returns_parts`
- `record_of_example`
- `seventh_cost_not_nm_when_excess_nonzero`

full_recovery_honest: no

The seed row is recovery=partial. Merge, undo, and record here are different operations from the pin's `merge_loses`, `two_additions_return_iff`, and `recorded`, so a theorem per topic does not carry the pin claims. OWE-5019 records the open remainder.

## Open

The pin's general statements stay outside this finite list: `merge_loses` on ninth size, `two_additions_return_iff` for every atom, `recorded` as the pair `(n, plain length)`, `identify_takes` for every even drop, and `readBack_none_phi`. Ledger K7's pair census is not in this home. The record triple is not the pin's pair.
