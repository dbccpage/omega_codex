# The middle sum for the quadratic cost (where action first appears, slice 5)

Node DER-347. Lean module `WitnessedDifference.QuadraticPathSum`
(`fm/lean/Math/WitnessedDifference/QuadraticPathSum.lean`, 18 theorems, receipt
`dag/derivations/08_succession/evidence/lean_receipts/wdp_quadratic_path_sum_verification.json`). Rust mirror
`code/rust/math/information_theory/succession/quadratic_path_sum.rs`. Spine rung 3 (Succession).

Tags used on this page: Witnessed (a Lean statement, checked in core Lean 4.33.0),
Derived (follows from witnessed statements by a written step), Supplied (taken as input),
Reading (an interpretation no theorem states).

## The question

Item 6 of the study asks for a finite statement of "the phases near the classical path
agree and the rest cancel". For the quadratic cost there is an exact one: the sum over the
middle configuration is the phase of one value of the action times a factor that does not
depend on the ends. The question is for which numbers of units to the turn that holds.

## Supplied

- The quadratic cost `a ((x - x0)^2 + (x2 - x)^2)`, integers `a`, `x0`, `x2`
  (admission `S5_additive_cost_target`).
- The amplitude carrier (admission `path_amplitude_carrier`, OWE-118). Its product is not
  assumed commutative.
- In the general statements, an element `z` with `pow z n = one`. It is not assumed
  primitive. A carrier with a primitive root for general `n` is owed (OWE-49).

Built here, not supplied: the Gaussian integers and the Eisenstein integers as pairs of
integers, with their carrier laws checked in Lean.

## Statements

| Statement | Lean name | Tag |
|---|---|---|
| `iph z n k` reads the integer `k` modulo `n`; it ignores multiples of `n` and sends sums to products | `iph_add_turns`, `iph_add` | Witnessed |
| A sum over all residues of a function of period `n` does not change under a shift | `sum_shift_one`, `sum_shift`, `sum_shift_int` (with `sum_congr_mem`) | Witnessed |
| Integer identities behind the law | `quad_algebra`, `square_period`, `odd_constant` | Witnessed |
| If `a ((2v - 1) + (2v - 1)) = n t`, the middle sum is `iph (a (2v^2 - 2v + 1) d^2)` times the sum over `y` of `iph (2 a y^2)`, with `d = x2 - x0` | `quadratic_middle_sum_general` | Witnessed |
| Odd `n = 2h + 1`: the factor in front is `iph (a (h + 1) d^2)` | `quadratic_middle_sum` | Witnessed |
| `n = 2`: the factor in front is `iph (a d^2)` | `two_units_middle_sum` | Witnessed |
| `n = 4`, `a = 1`: no `v`, `t` meet the hypothesis | `four_units_no_shift` | Witnessed |
| `n = 4`, `a = 1`, Gaussian integers: with `x0 = 0`, the middle sum is `0` for `x2` in `[0, 2]` and `4i` for `x2` in `[1, 3]` | `gi_turn`, `four_units_middle_sum` | Witnessed |
| `n = 3`, `a = 1`, Eisenstein integers: the end-free factor is `-1 - 2w`, and the law holds with it for all ends | `ew_turn`, `three_units_factor`, `three_units_middle_sum` | Witnessed |

## The dividing line

A note supplied by the requester states, as witnessed in exact arithmetic for `n` from 2
to 16, that the middle sum is "a phase of the ends times an end-free factor" exactly when
`n / gcd(n, 2a)` is odd, and that otherwise it vanishes for ends of one parity.

What is here: the hypothesis of the general law, `n` divides `2a(2v - 1)` for some `v`,
is solvable exactly when `n / gcd(n, 2a)` is odd. That equivalence is checked in the Rust
mirror for `n` up to 24 and `|a|` at most `n`; it is not a Lean statement. The Lean
statements give the law under the hypothesis, and one failure where it has no solution
(four units). The vanishing by parity for every even case is not stated.

## Readings (not Lean statements)

- For odd `n`, `a (h + 1) d^2` is the cost `a ((m - x0)^2 + (x2 - m)^2)` of the path
  through the midpoint `m = (x0 + x2) (h + 1)`, read modulo `n`. That the midpoint is
  where the cost is stationary is not stated here.
- The end-free factor as a Gauss sum.

## Prior nodes used or compared

- DER-344: `AmpCarrier`, `sum` and its list laws, `sq`, `intAmps` (imported).
- DER-343: `PhaseCarrier`, `pow`, `pow_add`, `pow_mod` (through DER-344).
- DER-107 `stationary_iff_variation`: stationarity on integer polynomial weights. Compared, not imported.
- DER-175 `nontrivial_sum_zero`. Compared, not imported.

## Finite check

`cargo test --offline --locked --manifest-path code/rust/Cargo.toml --test spine_succession quadratic_path_sum`
runs seven tests in checked `i128` arithmetic. The carrier is the integer group ring of
the cyclic group of order `n`, with `z` the generator.

| Test | Range |
|---|---|
| `general_law_holds_wherever_the_hypothesis_holds` | `n` 1 to 12, `a` and `v` in `-n..=n` meeting the hypothesis, ends in `-1..=n` |
| `hypothesis_is_solvable_exactly_when_the_reduced_modulus_is_odd` | `n` 1 to 24, `a` in `-n..=n` |
| `odd_law_with_the_inverse_of_two` | `n` = 1, 3, 5, 7, 9, 11, all `a` in `-n..=n`, all ends |
| `two_six_and_ten_units` | `n` = 2 with `a` in `-3..=3`; `n` = 6 and 10 with `a` = 1 |
| `four_units_fail` | no `v` in `-50..=50`; Gaussian image of the middle sum for all ends |
| `three_units_factor_is_not_zero` | Eisenstein image: factor `-1 - 2w`, norm 3 for all ends |
| `invalid_inputs_are_refused` | zero modulus, length mismatch, overflow |

A mirror on finite instances, not a proof.

The period-four Lean fixture fixes the initial endpoint at zero. The Rust check
evaluates all 16 pairs of endpoint residues in `0..4`. An all-integer-endpoint
period-four theorem is not stated. Successful finite-law checks require evaluated
values on both sides; two refused computations do not count as agreement.

## Receipt history

This node was DER-345 on the original PR branch and is DER-347 after integration
with PR #89. The original source receipt and execution receipt bound to `7f573c16`
are preserved under `docs/lean_receipt_history/pr88_7f573c16/` and
`docs/gated_execution_receipts_history/pr88_7f573c16/`. The theorem statements are
unchanged; current receipts bind the corrected identifier comments and node mapping.

## Mutations

`code/rust/checks/checks_g09/tests/test_quadratic_path_sum_mutations.rs`: 15 one-place
changes of a statement or definition, each of which must fail to compile, with the
unchanged file as control. None removes a hypothesis by name.

## What this does not show

- That the hypothesis is necessary, or what the middle sum is in every case where it fails.
- The size of the end-free factor, or that it is not zero, beyond three units.
- Any statement about stationarity, a first-order variation or a conserved count.
- More than one middle configuration.
- A carrier with a primitive root for general `n`, and every limit.
- That any cost is a physical action.
