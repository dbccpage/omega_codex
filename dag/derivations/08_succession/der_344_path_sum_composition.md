---
id: "DER-344"
code: "ACT-PATH-SUM-COMPOSITION"
title: "Finite Path Sums: Composition over a Supplied List of Middle Configurations and a Noncancelling Two-Configuration Sign Fixture"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.PathSum"
lean_file: "fm/lean/Math/WitnessedDifference/PathSum.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_path_sum_verification.json"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-118"
  - "TFQ-0550"
  - "DER-343"
children:
  - "OWE-49"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_path_sum_mutations.rs"
  - "code/rust/tests/spine/succession.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-344: Finite Path Sums: Composition over a Supplied List of Middle Configurations and a Noncancelling Two-Configuration Sign Fixture

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), SUPPLIED (an input of the statement), READING (an interpretation that no theorem states), OPEN (no answer is claimed).

SUPPLIED: a carrier `A` with a product that is associative with a unit (the `PhaseCarrier` of DER-343), a zero, and an addition that is associative and commutative with `0 + a = a`, such that `a (b + c) = a b + a c`, `(a + b) c = a c + b c`, `a 0 = 0` and `0 a = 0` (`AmpCarrier`); a list `cfg` of configurations; a one-step amplitude `K : V → V → A`. The product is not assumed commutative.

Definitions. `sum xs f` is `f x₁ + (f x₂ + (… + 0))`. `amp K cfg 0 a b = K a b` and `amp K cfg (n + 1) a b = sum cfg (fun x => K a x * amp K cfg n x b)`. `Full V` is the step relation that always holds. `through a w b` is the path of TFQ-0550 over `Full V` from `a` through the configurations of the list `w` to `b`. `pathWeight K p` is the product of `K` over the steps of `p`. `words cfg n` is the list of all lists of `n` entries of `cfg`.

DERIVED:

1. `amp_compose`: for all `m`, `n`, `a`, `b`: `amp K cfg (m + n + 1) a b = sum cfg (fun x => amp K cfg m a x * amp K cfg n x b)`.
2. `amp_eq_sum_over_paths`: for all `n`, `a`, `b`: `amp K cfg n a b = sum (words cfg n) (fun w => pathWeight K (through a w b))`.
3. `pathWeight_is_phase`: for `K x y = pow z (cost x y)` and every path `p` over `Full V`: `pathWeight K p = pathPhase z cost p`.
4. Over the integers with `z = −1`, `cfg = [0, 1]` and `cost x y = (x − y)²`: `amp 1 a b = 2 · K a b` for all `a`, `b` in `[0, 1]` (`sign_two_step`); `Σ_y (−1)^(y·y) = 0` and `Σ_y (−1)^y = 0` over `[0, 1]` (`sign_single_sum_zero`, `sign_linear_cancels`).

The list laws used are `sum_congr`, `sum_append`, `sum_map`, `sum_flatMap`, `mul_sum`, `sum_mul`, `sum_add`, `sum_zero` and `sum_swap`.

## §2. Derivation

Step 1 (sums). Each list law is an induction on the list. `sum_add` uses associativity and commutativity of the addition to regroup four terms. `sum_swap` is an induction on the outer list, with `sum_zero` for the empty case and `sum_add` for the cons case.

Step 2 (composition). Induction on `m`, for all `a`. For `m = 0` both sides are the defining sum. For `m + 1`: unfold the left side once, rewrite `amp (m + n + 1) y b` by the hypothesis, move `K a y` inside the inner sum (`mul_sum`), exchange the two sums (`sum_swap`), and on the right unfold `amp (m + 1) a x` and move `amp n x b` inside (`sum_mul`). The terms agree by associativity of the product.

Step 3 (sum over paths). Induction on `n`, for all `a`. For `n = 0` the only word is empty and the path is the single step, with weight `K a b * 1`. For `n + 1`, `words` is a `flatMap` over the first middle configuration; `sum_flatMap` and `sum_map` split the sum accordingly, the hypothesis rewrites the inner sum, and `mul_sum` moves `K a x` out.

Step 4 (phase). `pathWeight_is_phase` is an induction on the path; both sides unfold to the same product.

Step 5 (fixtures). Decided by evaluation.

**Rust verification.** `cargo test --manifest-path code/rust/Cargo.toml --test spine_succession path_sum` runs six finite mirror tests with checked integers. The finite cases include composition on all 625 kernels with entries in {−2, −1, 0, 1, 3} on two configurations for three lists, `m, n ≤ 3` and all ends (120000 cases); composition and the path sum on all 512 sign kernels on three configurations; the path sum for `n ≤ 5` on the 625 kernels; the count `3^n` for the kernel of ones; the three Lean fixtures; and the middle sum with signs on 2, 3, 4 and 6 configurations. An additional regression covers malformed kernels, invalid indices, repeated list entries, and overflow.

## §3. Lean Correspondence

| Statement | Lean declaration |
|---|---|
| The carrier | `AmpCarrier` |
| Sum over a list and its laws | `sum`, `sum_congr`, `sum_append`, `sum_map`, `mul_sum`, `sum_mul`, `sum_add`, `sum_zero`, `sum_swap`, `sum_flatMap` |
| Amplitude | `amp` |
| Composition | `amp_compose` |
| Full step relation, path through a list, weight, words | `Full`, `through`, `pathWeight`, `words` |
| Sum over paths | `amp_eq_sum_over_paths` |
| Weight is phase | `pathWeight_is_phase` |
| Integer carrier, cost, sign kernel | `intAmps`, `sq`, `signK` |
| Sign fixtures | `sign_two_step`, `sign_single_sum_zero`, `sign_linear_cancels` |

All 15 theorems are in namespace `WitnessedDifference.PathSum`; their axioms are within `propext` and `Quot.sound` (receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_path_sum_verification.json`).

## §4. Admissions and Neighbours

The DAG names `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03), and `path_amplitude_carrier` (OWE-118). The general path sum takes `AmpCarrier` as a parameter. The integer fixtures instantiate it. The configuration list and the kernel are separate inputs.

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic (S0_lean_core_host).
- from `OWE-03` (requires_admission): the per-step cost behind the one-step amplitude is an input (S5_additive_cost_target).
- from `OWE-118` (requires_admission): the amplitude carrier supplies the laws for adding path weights.
- from `TFQ-0550` (derives): the sum is over the `FinitePath` of TFQ-0550 on the full step relation.
- from `DER-343` (derives): `PhaseCarrier`, `pow`, `pathPhase` and `intPhases` are imported.
- to `OWE-49` (motivates_bridge; OWED): only the sign is constructed; the quadratic law at odd `n` needs a carrier with a primitive root.

Compared and not imported: TFQ-0615 (`amp`, a walk amplitude over a phase with no full turn), DER-175 (`nontrivial_sum_zero`).

## §5. Source Provenance and Differences from the Source

New statements for the fourth slice of the study "where action first appears" of 2026-11-13. Nothing is copied from a legacy repository. The study's brief named a path-sum module of another repository as material; it was not opened and nothing is taken from it. The correction that the single quadratic sum vanishes when the number of units to the turn is 2 modulo 4 was Supplied in a note by the requester; here only the case of two units is decided.

Named modelling inputs (not Lean axioms): the carrier, the list of configurations, the one-step amplitude, and the fixture `intAmps`, `sq`, `signK`.

## §6. Limits and What Is Not Claimed

- No root of one other than `−1` is constructed in Lean.
- The list `cfg` is any list. No statement says the amplitude is independent of the order or of repeats in the list.
- The quadratic composition law at odd `n` and its failure at `n = 4` are not stated.
- No stationarity condition, no conserved count and no limit is stated.
- Not claimed: that amplitudes of physical alternatives add, that any cost is a physical action, or that `amp` is a physical propagator.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
