---
id: "DER-15020"
code: "SPINE-TEST1C-RESIDUE-REFINEMENT"
title: "Regime A Reasoning Refinement: Residue Monotonicity, Separating-Step Progress, Sharp n-1 Worst Case, and Constructive Decreasing-Multiplicity Optimal Binary Coding"
stage: "08_spine"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.ResidueRefinement"
lean_file: "fm/lean/WitnessedDifference/ResidueRefinement.lean"
parents:
  - "DER-13004"
  - "DER-13005"
  - "DER-13006"
  - "DER-15009"
rust_checks:
  - "code/rust/math/information_theory/information/residue_refinement.rs"
  - "code/rust/checks/checks_g07/tests/test_residue_refinement.rs"
  - "code/rust/checks/checks_g09/tests/test_residue_refinement_mutations.rs"
holds_on:
  - "S0_lean_core_host"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-15020: Regime A Reasoning Refinement (Fixed Records, Appended Channels)

Wave 2 Test 1c (`H_refinement`, Reasoning leg) on pinned post-#337 base `17dab78b`.
This derivation establishes exact combinatorial refinement rates for finite report families on a
fixed finite record set `Fin n` when additional channels are appended (Regime A), and keeps this
regime explicitly separated from fixed-population sample coverage (Regime B) and row-preserving
record growth / drift stalls (Regime C, see `DER-15021`).

## 1. Mathematical Statement

**Claim label: DERIVED.** Layer: formal finite combinatorics and constructive coding over
`Reasoning.ReportClosure` (`DER-13004`), `Reasoning.ReportDescent` (`DER-13005`), and
`Reasoning.SummarySufficiency` (`DER-13006`).

Let `Fam f n r := Fin f -> Fin n -> Fin r` be a family of `f` finite reports on `n` records
with alphabet `Fin r`, let `a : Fin n -> Int` be a target readout, and let `appendReport F q`
append channel `q : Fin n -> Fin r`. Define:

- `residueCount F a`: the number of ordered conflicting pairs `(x, y) : Fin n x Fin n`
  with `Same F x y` and `a x != a y` (twice the number of unordered conflicting pairs `{x, y}`).
- `classCount F`: the constructive count of inhabited joint signatures via least-index fibre
  representatives `isClassRep F x` (requiring no quotient choice).
- `maxFibreValues F a` (`D`): the maximum number of distinct values of `a` inside any single
  `F`-fibre (`0` at `n = 0`).
- `minBits d` (`B(d)`): the least `b <= d` with `d <= 2^b`.

The Lean module `WitnessedDifference.ResidueRefinement` establishes:

1. **Zero-residue equivalence and boundary cases (`residueCount_eq_zero_iff_recoverable`,
   `boundary_cases_residue_and_class`):**
   `residueCount F a = 0 <-> Recoverable F a`, with explicit checks at `n = 0` (`R = 0, c = 0`),
   `n = 1` (`R = 0, c = 1`), `f = 0` (`n >= 1 => c = 1`), `r = 0` (`f >= 1 => n = 0`), and
   `r = 1` (`R' = R` and no `SeparatingStep`).
2. **Monotonicity and strict separating progress (`residueCount_append_le`, `classCount_le_n`,
   `classCount_append_ge`, `separatingStep_progress`, `firstConflictIndicator_separating`):**
   Every append satisfies `R' <= R` and `c <= c' <= n`. Every `SeparatingStep F a q`
   (splitting at least one conflicting pair) satisfies `R' + 2 <= R` (both ordered directions
   `(x, y)` and `(y, x)` drop) and `c + 1 <= c' <= n`. Whenever `r >= 2` and `R > 0`,
   `firstConflictIndicator` constructs an explicit separating binary channel.
3. **Continuation policy termination and exact `n - 1` sharpness
   (`continuation_policy_terminates_le_n_sub_classCount`, `singletonPrefix_residueCount`,
   `singletonPrefix_sharp_n_sub_one`):**
   Any policy supplying a `SeparatingStep` while `R > 0` reaches `R = 0` (`Recoverable`) in at
   most `n - classCount F_0` steps. Conversely, for every `n >= 2`, the singleton indicator family
   `singletonPrefix n t` on `idReadout n` satisfies `R_t = (n - t)(n - t - 1)` for all `t <= n`,
   remaining non-recoverable for every `t < n - 1` and reaching `R = 0` at `t = n - 1`.
4. **Binary transcript lower bound (`le_two_pow_minBits`, `minBits_le_of_le_two_pow`,
   `minBits_small_values`, `transcript_lower_bound`):**
   Any `b` binary channels appended to `F` that make `a` recoverable must satisfy
   `maxFibreValues F a <= 2^b`, hence `minBits (maxFibreValues F a) <= b`.
5. **Constructive decreasing-multiplicity `alternatingBit` optimal coding
   (`alternatingBit_simultaneous_halving`, `iterAlternating_residue_exp_decay`,
   `iterAlternating_maxFibreValues_le_one`, `recoverable_of_maxFibreValues_le_one`,
   `iterAlternating_exact_optimal_termination`, `residueCount_le_sq`,
   `iterAlternating_normalized_rate_q`):**
   Inside each current `F`-fibre, sorting distinct values of `a` by decreasing record multiplicity
   `w_1 >= w_2 >= ... >= w_d` and assigning alternating bits `0, 1, 0, 1, ...` achieves
   simultaneously `2 * R' <= R` (via the exact natural-number parallelogram identity
   `2(P^2 + Q^2) = (P + Q)^2 + (P - Q)^2` and `0 <= P - Q <= w_1`) and `2 * D' <= D + 1`.
   Iterating `t` steps gives `2^t * R_t <= R_0`, rational normalized bound
   `R_t / n^2 <= 1 / 2^t <= 1 / t` for `n >= 1, t >= 1` (instantiating the `H_refinement` rate
   schema with `(C, N_0, k) = (1, 1, 1)`), and exact termination `R_{B(D)} = 0` matching the
   transcript lower bound.
6. **Multiplicity-imbalance countercheck (`mult20_countercheck_certified`):**
   On `n = 20` records with `d = 8` readout values of multiplicities `(4, 4, 4, 4, 1, 1, 1, 1)`,
   initial ordered residue is `R_0 = 332` (`R_0 / 2 = 166`). A naive heavy/light value-count
   split `[4, 4, 4, 4]` vs `[1, 1, 1, 1]` yields `204 > 166` (failing pair-halving), whereas
   `alternatingBit` yields `[4, 4, 1, 1]` vs `[4, 4, 1, 1]` with `R_1 = 132 <= 166`, and reaches
   `R_3 = 0` at `B(8) = 3`.

**Scope boundary (labelled-table coding vs unseen-label learning):** `alternatingBit` inspects
the declared readout table `a` on the fixed finite record set `Fin n` to construct an optimal
refining binary channel. This establishes an exact **labelled-table coding** bound, not an
unseen-label generalization or statistical learning rate.

## 2. Lean 4 Correspondence and Dependencies

Module: `WitnessedDifference.ResidueRefinement` (`fm/lean/WitnessedDifference/ResidueRefinement.lean`).
Dependencies verified via `#print axioms` on every exported theorem: strictly within
`{propext, Quot.sound}` (zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `admit`,
zero `native_decide`).

## 3. Rust Replay and Statement-Mutation Checks

- Kernel: `code/rust/math/information_theory/information/residue_refinement.rs` (`FamTable`, `min_bits`,
  `run_alternating_schedule`, `audit_mult20_countercheck`; exact integers and `BigRational` only,
  zero floats, checked arithmetic and bounds-checked lookups returning typed `Refused`).
- Finite check suite: `code/rust/checks/checks_g07/tests/test_residue_refinement.rs`
  (`der15020_regime_a_monotonicity_sharpness_and_mult20_countercheck` and
  `test1c_checked_arithmetic_ordering_and_refusal_paths`).
- Lean statement mutations (`code/rust/checks/checks_g09/tests/test_residue_refinement_mutations.rs`):
  `M01` (factor-of-2 residue drop strengthened to `+ 3`), `M02` (premature stopping prefix claims
  `R_t = 0`), `M03` (naive heavy/light split on `(4,4,4,4,1,1,1,1)` claims pair-halving) — all
  rejected by Lean 4.33.0 under `OMEGA_TEST_LEAN_MUTATIONS=1`.

## 4. Terms and Claim Hygiene Summary

Terms: `S0_lean_core_host` only.

1. **What it supports:** In this finite labelled-table model (Regime A), appending any channel is
   monotone in ordered residue `R`, every separating step drops `R` by at least `2` and raises
   `classCount` by at least `1` (terminating in `<= n - classCount F_0` steps, sharp at `n - 1`),
   binary recovery requires at least `B(D)` bits, and `alternatingBit` simultaneously halves `R`,
   satisfies `R_t / n^2 <= 1 / 2^t <= 1 / t`, and terminates at exact step `B(D)`.
2. **What it does not support:** It does not establish unseen-label statistical generalization,
   continuous-domain error convergence, or decay when new conflicting records arrive under fixed
   channel capacity (see `DER-15021` Regime C).
3. **Narrowest defensible claim:** On fixed finite record sets `Fin n` with explicit readout `a`
   and alphabet size `r >= 2`, `alternatingBit` achieves exact instance-optimal binary recovery
   in `B(D)` appended channels with exponential pair-residue decay `2^t * R_t <= R_0`.
4. **Next test needed:** Cross-domain integration against the QM (`Test 1a`) and Regge
   (`Test 1b`) refinement legs in Wave 2 synthesis, keeping Regime A coding bounds strictly
   separated from Regime B sample coverage and Regime C drift obstructions.
