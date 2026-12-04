# DER-9309

Omega node today: OWE-5006.

Counted discharge of the seventh seed. The Lean module is `fm/lean/WitnessedDifference/H3DischargeSeventh.lean`. The Rust search is `code/rust/checks/checks_g10/src/h3_discharge_seventh.rs`. The caller is `code/rust/checks/checks_g10/tests/h3_discharge_seventh.rs`.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Cited sources: `lean4/Seventh/State.lean`, `lean4/Seventh/Step.lean`, `lean4/Seventh/Compare.lean`, `lean4/Seventh/Rename.lean`, `lean4/Seventh/Cost.lean`, `paper/seventh/claim_ledger.md`, `code/seventh/cost.py`.

## Lower bound

Task: reach a counted state of `n` terms and `m` assertions from `(0, 0)`, and add `n` terms and `m` assertions from a state that already has a term.

Comparison class: adding a term, and adding an assertion only when a term is already present.

Cost measure: the number of those changes.

On a target with `m = 0` or `0 < n`, every walk from `(0, 0)` to `(n, m)` has length `n + m`, and one such walk exists. From a state whose term count is already positive, every walk that adds `n` terms and `m` assertions has length `n + m`, and one such walk exists. A target `(0, m)` with `m > 0` is not reached from `(0, 0)`.

## Headlines in the pin

`State.lean`: `empty_size` says the empty state has size 0. `NSt.size` is the term count plus the assertion total. `size_addTerm7` says a fresh term raises that size by one.

`Step.lean`: `first_change_adds_term` says the only change out of the empty state adds a term. `reach7_empty_iff` says the empty state is reached only from itself, in zero changes. `Step7.size_step`, stated in `Cost.lean` about one `Step7`, says one change moves the size by exactly one.

`Compare.lean`: `sixth_cost_fails` says the one-term state is one seventh change from empty, while `costA6` of its named form is 5, and every sixth walk from `givenA4` to that named state has length at least 2. Ledger row D13 records that split. `code/seventh/cost.py` records the same one-term state as size 1 here and as the sixth formula 2.

`Rename.lean`: `size_rename7` says rewriting terms leaves the size unchanged. The file closes on `fewest_changes7_every_writing`. Ledger row D7 records `size_rename7`.

Ledger row D4 records `fewest_changes7` together with `Step7.size_step`: the fewest changes to a well-formed state equal its size.

## Witnessed here

`empty_size` and `state_size`: the counted size is `n + m`, and `(0, 0)` has size 0.

`size_step`: one counted step changes that size by exactly 1. `first_change_adds_term`: the only step from `(0, 0)` ends at `(1, 0)`. `reach_empty_iff`: a walk to `(0, 0)` is the zero-length walk that starts there.

`compare_one_term`: on one term, no assertion, and loop count 0, the seventh size is 1, the sixth loop cost `n + m + 2 * (2 - min(loop, 1)) - 3` is 2, and the sixth potential `n + m + 2 * lost` is 5. The seventh size differs from both.

`rename`: swapping the two concrete term names on the state with `n = 2` and `m = 4` leaves `n + m` unchanged. The swap is a two-name function, not `Equiv.Perm`.

`fewest_changes7`: for `m = 0` or `0 < n`, the walk from `(0, 0)` to `(n, m)` has length `n + m`, and so does the walk from a state that already has a term which adds `n` terms and `m` assertions. `fewest_changes7_has_term` is the from-term clause with no extra restriction on the added pair. `no_asserts_from_empty` is the `(0, m)` refusal.

full_recovery_honest: no

The seed row is recovery=partial. The counted walks here only add, while the pin's `Step7` also removes and identifies, so this account does not carry the lower bound over the pin's class. OWE-5006 records the open remainder.

## Proof lemmas

Used by those witnessed claims, and not pin declarations: `size_reach`, `Reach.trans`, `add_eq_zero`, `reach_add_terms_at`, `reach_add_asserts`, `pos_add_right`, `length_eq_gap`, `added_gap`, `reach_from_empty`, `fewest_from_empty`, `zero_terms_only_empty`.

## Still open

Not carried from `State.lean`: `WF`, `Legal`, `addTerm` on finsets, `addAssertion`, `remove`, `identify`, `total`, `name`, `forget`, `empty_wf`, `eq_empty_of_wf`, `total_addTerm7`, `size_addTerm7`, `addTerm_wf`, `size_oneTerm7`, and the name/forget commutation lemmas.

Not carried from `Step.lean`: `Step6.forget`, `Step7.name`, `Step7.wf`, `Step7.nonempty_out`, `Step7.nonempty`, `Reach7.trans`, `Reach7.single`, `Reach7.wf`, `Reach7.nonempty`, `Reach6.forget`, `Reach7.name`. The counted `reach_empty_iff` is not the finset statement.

Not carried from `Compare.lean`: `results_forget_A`, `results_forget_B`, `results_name`, `sixth_never_empty`, `empty_is_new`, `criterion_survives`, `costA6_oneTerm7` as a statement about named states, `size_difference_survives`, `names_merged_vacuous`. The concrete split does not carry the sixth reachability quantifier.

Not carried from `Rename.lean`: `rename7` for `Equiv.Perm`, `rename4_name`, `forget_rename4`, `rename7_addTerm`, `rename7_addAssertion`, `rename7_remove`, `rename7_identify`, `size_rename7` for every permutation, `wf_rename7`, `rename7_empty`, `Step7.rename`, `Reach7.rename`, `fewest_changes7_every_writing`.

Not carried from `Cost.lean` past the counted length: `Reach7.size_le`, `Reach7.size_parity`, `fewest_changes7_lower` on the nameless finset state, `Contains7`, `reach7_of_contains`, `reach7_by_additions`, `shortest_are_additions`, and the removal and identification steps. Those two steps are outside this carrier.
