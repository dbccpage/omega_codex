---
id: "DER-347"
code: "ACT-QUADRATIC-MIDDLE-SUM"
title: "The Middle Sum for the Quadratic Cost: When the Number of Units to the Turn Divides 2a(2v - 1) for Some Integer v, the Sum over One Middle Configuration Is a Phase of the Ends Times a Factor That Does Not Depend on the Ends; This Covers Every Odd Number of Units and Two Units, and Fails at Four"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.QuadraticPathSum"
lean_file: "fm/lean/Math/WitnessedDifference/QuadraticPathSum.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_quadratic_path_sum_verification.json"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-118"
  - "DER-344"
children:
  - "OWE-49"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_quadratic_path_sum_mutations.rs"
  - "code/rust/tests/spine/succession.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-347: The Middle Sum for the Quadratic Cost: When the Number of Units to the Turn Divides 2a(2v - 1) for Some Integer v, the Sum over One Middle Configuration Is a Phase of the Ends Times a Factor That Does Not Depend on the Ends; This Covers Every Odd Number of Units and Two Units, and Fails at Four

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), SUPPLIED (an input of the statement), READING (an interpretation that no theorem states), OPEN (no answer is claimed).

SUPPLIED: an amplitude carrier `A` (`AmpCarrier` of DER-344, admission `path_amplitude_carrier`); an element `z` of `A` and a natural number `n > 0` with `pow z n = one`; integers `a`, `x0`, `x2`. The product of `A` is not assumed commutative and `z` is not assumed primitive.

Definition. `iph z n k = pow z ((k mod n).toNat)` for an integer `k`.

DERIVED:

1. `iph_add_turns`: `iph z n (k + n t) = iph z n k`. `iph_add`: `iph z n (j + k) = iph z n j * iph z n k`.
2. `sum_shift_int`: if `g (y + n) = g y` for all integers `y`, then for every integer `c`, `Σ_(x<n) g (x + c) = Σ_(x<n) g x`.
3. `quadratic_middle_sum_general`: if integers `v`, `t` satisfy `a ((v + v − 1) + (v + v − 1)) = n t`, then with `d = x2 − x0`

   `Σ_(x<n) iph (a ((x − x0)² + (x2 − x)²)) = iph (a (2v² − 2v + 1) d²) * Σ_(y<n) iph (a (y² + y²))`.

4. `quadratic_middle_sum`: for `n = 2h + 1` the first factor is `iph (a (h + 1) d²)`.
5. `two_units_middle_sum`: for `n = 2` the first factor is `iph (a d²)`.
6. `four_units_no_shift`: no integers `v`, `t` satisfy `(v + v − 1) + (v + v − 1) = 4 t`. `four_units_middle_sum`: over the Gaussian integers with `z = i`, `a = 1`, `x0 = 0`, the middle sum is `0` for `x2` in `[0, 2]` and `4i` for `x2` in `[1, 3]`.
7. `three_units_factor`, `three_units_middle_sum`: over the Eisenstein integers with `z = w`, `a = 1`, the second factor is `−1 − 2w`, and the law of item 4 holds with it for all integer ends.

## §2. Derivation

Step 1 (integer phase). `iph_add_turns` is `(k + n t) mod n = k mod n`. For `iph_add`, the residues of `j` and `k` are natural numbers `u`, `v`; `pow z (u + v) = pow z ((u + v) mod n)` by `pow_mod` of DER-343, and `(j + k) mod n = (u + v) mod n`.

Step 2 (shift). `sum_shift_one` splits `range (n + 1)` once at the end and once at the front; the two sums differ by the order of one addition. `sum_shift` is an induction on the shift, using the period once for the residue that wraps. `sum_shift_int` replaces an integer shift by its residue.

Step 3 (general law). Put `m = x0 + v d` and `G y` the term at `x = y + m`. The identity `quad_algebra` gives the exponent at `y + m` as `a (2v² − 2v + 1) d² + a (y² + y²) + (a ((2v − 1) + (2v − 1))) (y d)`. The hypothesis turns the last term into a multiple of `n`, which `iph_add_turns` drops, and `iph_add` splits the rest into the two factors. So `G y` is the front factor times `iph (a (y² + y²))`, and `G` has period `n` by `square_period`. The middle sum is `Σ G (x − m)`, which equals `Σ G x` by `sum_shift_int`; the front factor then moves out of the sum (`mul_sum` of DER-344).

Step 4 (cases). For `n = 2h + 1` take `v = h + 1`, `t = a + a`; `odd_constant` shows `a (2v² − 2v + 1) d² = a (h + 1) d² + n (a h d²)`. For `n = 2` take `v = 0`, `t = −a`.

Step 5 (fixtures). The carrier laws of the two pair carriers are checked by normalising products and linear arithmetic. `four_units_no_shift` is a parity argument done by linear arithmetic. The remaining fixtures are decided by evaluation.

**Rust verification.** `cargo test --offline --locked --manifest-path code/rust/Cargo.toml --test spine_succession quadratic_path_sum` runs seven tests in checked `i128` arithmetic, with the integer group ring of the cyclic group of order `n` as carrier: the general law for `n` up to 12 wherever the hypothesis holds; solvability of the hypothesis exactly when `n / gcd(n, 2a)` is odd, for `n` up to 24; the odd law for `n` up to 11; two, six and ten units; the failure at four units in the Gaussian image; the factor at three units in the Eisenstein image; refusal of invalid inputs. A mirror on finite instances, not a proof.

## §3. Lean Correspondence

| Statement | Lean declaration |
|---|---|
| Integer phase | `iph`, `iph_add_turns`, `iph_add` |
| Shift of a sum | `sum_congr_mem`, `sum_shift_one`, `sum_shift`, `sum_shift_int` |
| Integer identities | `quad_algebra`, `square_period`, `odd_constant` |
| General law | `quadratic_middle_sum_general` |
| Odd case, two units | `quadratic_middle_sum`, `two_units_middle_sum` |
| Gaussian integers, four units | `gauss`, `gi`, `gi_turn`, `four_units_no_shift`, `four_units_middle_sum` |
| Eisenstein integers, three units | `eisenstein`, `ew`, `ew_turn`, `three_units_factor`, `three_units_middle_sum` |

All 18 theorems are in namespace `WitnessedDifference.QuadraticPathSum`; their axioms are within `propext` and `Quot.sound` (receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_quadratic_path_sum_verification.json`).

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03), `path_amplitude_carrier` (OWE-118).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-03` (requires_admission): the quadratic per-step cost is an input.
- from `OWE-118` (requires_admission): the sums are taken in an `AmpCarrier`.
- from `DER-344` (derives): `AmpCarrier`, `sum` and its list laws, `sq` and `intAmps` are imported.
- to `OWE-49` (motivates_bridge; OWED): carriers are built only for three and four units; a primitive root for general `n` is owed.

Compared and not imported: DER-107 (`stationary_iff_variation`), DER-175 (`nontrivial_sum_zero`).

## §5. Source Provenance and Differences from the Source

New statements for the fifth slice of the study "where action first appears" of 2026-11-13. Nothing is copied from a legacy repository. The target for odd `n`, the failure at four units and the dividing line `n / gcd(n, 2a)` odd were Supplied in two notes by the requester, where they are reported as witnessed in exact arithmetic for small `n`. The Lean statements here were written and checked from those targets. The general law is stated under the hypothesis that `n` divides `2a(2v − 1)` for some `v`; the notes' form with `4u = 1` modulo the reduced modulus is not stated.

Named modelling inputs (not Lean axioms): the carrier, the element `z` with a full turn, the quadratic cost, and the fixtures `gauss`, `gi`, `eisenstein`, `ew`.

## §6. Limits and What Is Not Claimed

- The hypothesis is sufficient. Its necessity is not stated; one failure is shown at four units.
- The second factor may be zero in a carrier with zero divisors or for a `z` that is not primitive. It is shown to be nonzero at three units only.
- One middle configuration only. Nothing is said about longer paths with the quadratic cost.
- READING: for odd `n` the exponent in front is the cost of the path through the midpoint. No theorem here says that path is stationary.
- Not claimed: any first-order variation, any conserved count, any limit, or that the cost is a physical action.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
