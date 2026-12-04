# DER-9306

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Lean: `fm/lean/WitnessedDifference/H3DischargeFourth.lean`, namespace `WitnessedDifference.H3DischargeFourth`.
Rust: `code/rust/checks/checks_g10/src/h3_discharge_fourth.rs` (`discharge_fourth`), test `code/rust/checks/checks_g10/tests/h3_discharge_fourth.rs`.
The Rust counts call `crate::h3_accounts::fourth_free`, `fourth_free_bra`, `fourth_ordered`, and `fourth_result_sum`. They do not rebuild a binomial word list.

Lower bound. Task: count free two-term writings at round `r` and compare them with the bra-once index shift. Comparison class: indices `i ≤ r` and the pairs `(1 + i, r - i)`, `(1 + i, r - i + 1)`. Cost measure: the number of writings. Ordered count `r + 1`. The two free counts sum to `r + 2`.

## Clauses

### Two-term closed form

- witness: `closed_form_sum`, `ordered_index`, `ordered_sum_through_100`
- status: witnessed for the round counts in paper D17: ordered `r + 1`, free `(r + 1) / 2 + 1`, bra-once `r / 2 + 1`, sum `r + 2`, and the ordered total through round 100 equal to `5151`
- source paths: `paper/fourth/claim_ledger.md` D17; `paper/fourth/paper.md` D17; `fm/lean/WitnessedDifference/H3DischargeFourth.lean`

Not restated, so the sequence half of D17 stays open: `C(i + j, i)` sequences to `(1 + i, j)`, `2^r` sequences in round `r`, and `2^101 - 1` across 100 rounds. Those are not proof lemmas of `closed_form_sum`.

### Bra-once bijection

- witness: `bra_once_bijection`, `bra_once_shift`, `bra_once_inverse`, `bra_once_injective`
- status: witnessed
- source paths: `paper/fourth/claim_ledger.md` D18; `paper/fourth/paper.md` D18

On names kept, `i ≤ r` maps `(1 + i, r - i)` to `(1 + i, r - i + 1)`. The index map is one-to-one, and subtracting one from the second component returns the pair. This is not the free unordered quotient. D18's claim that the map commutes with every change of a general counted state is not restated.

### `lean4/Fourth/Rename.lean`

- witness: `swap_preserves_size_and_legal` on `given4` (names `0`, `1`; `m01 = 1`; other multiplicities `0`)
- status: witnessed for size and legality under that one transposition. The file as a whole is still-open.
- source paths: `paper/fourth/claim_ledger.md` D11; `lean4/Fourth/Rename.lean` (`size_rename4`, `legal_rename4`)

`renameSwap` uses `M'(u, v) = M(π u, π v)` for the swap of `0` and `1`. Size stays `3`. Both diagonals stay `0`. Names move to `1` and `0`.

Not restated, and not proof lemmas of this one state: `rename4` for `Equiv.Perm`, `total_rename4`, `wf_rename4`, `simple_rename4`, `Step4.rename`, `Reach4.rename`, `result4_iff_A`, `result4_iff_B`, `fewest_changes4_every_writing_A`, `fewest_changes4_every_writing_B`, `reach4_iff_some_writing`.

### `lean4/Fourth/Answers.lean`

- witness: `answers_diag_blocks` on `given4`
- status: witnessed for paper D3 on this one state: the state is legal, adding a diagonal multiplicity is not, adding `bra` is. The file as a whole is still-open.
- source paths: `paper/fourth/claim_ledger.md` D3; `lean4/Fourth/Answers.lean` (`Try4.obstructed_iff`)

Not restated: `Try4.legal_iff`, `Try4.step4_or_xrx`, `Step4.toTry4`, `addTerm_unobstructed4`, `addAssertion_again_unobstructed`, `build_answer4`, `build_answer4_reverse`, `no_change_asserts_xrx4`, `xrx_outcome_unreachable4`, `two_sequences4`, `two_sequences_counted`.

### `lean4/Fourth/State.lean`

- witness: `given_state_size`
- status: witnessed for the concrete given writing: names `0` and `1`, size `3`, legal. The file as a whole is still-open.
- source paths: `paper/fourth/claim_ledger.md` D1; `lean4/Fourth/State.lean` (`size_givenA4`, `givenA4_legal`, `names_apart_of_legal`)

Not restated: `ofSt`, `toSt`, `ofSt_toSt`, `toSt_ofSt`, `size_addTerm`, `size_addAssertion`, `givenB4` and its size `4`.

### `lean4/Fourth/Step.lean`

- witness: `add_bra_raises_size`
- status: witnessed on this one state: adding `bra` raises size by one, stays legal, and is a different state. The file as a whole is still-open.
- source paths: `paper/fourth/claim_ledger.md` D8 (`Step4.size_eq`); `lean4/Fourth/Step.lean`

Not restated: `Step4.legal`, `Step4.wf`, `Reach4.eq_of_zero`, `Step2.toStep4`, `Reach4.toReach2`, `Step4.toStep2`.

## Recovery

`full_recovery_honest`: no

Still open: D17's binomial sequence counts; D18 on a general counted state; `Rename.lean` beyond one transposition of one state; the Answers, State, and Step declarations listed above.

## Close

The seed row is recovery=partial. Lattice paths equal the binomial count, and the summed powers through round 100 follow the closed recurrence.
