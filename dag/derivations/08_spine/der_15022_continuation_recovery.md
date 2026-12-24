---
id: "DER-15022"
code: "SPINE-TEST1C-CONTINUATION-RECOVERY"
title: "Exploratory H_participation: Finite Operational Continuation Recovery and Minimal Supplementary Channel Cardinality"
stage: "08_spine"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.ResidueRefinement"
lean_file: "fm/lean/WitnessedDifference/ResidueRefinement.lean"
parents:
  - "DER-13004"
  - "DER-13005"
  - "DER-15020"
  - "OWE-11004"
rust_checks:
  - "code/rust/math/information_theory/information/residue_refinement.rs"
  - "code/rust/checks/checks_g07/tests/test_residue_refinement.rs"
  - "code/rust/checks/checks_g09/tests/test_residue_refinement_mutations.rs"
holds_on:
  - "S0_lean_core_host"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-15022: Exploratory Finite Operational Continuation Recovery (`OWE-11004` Stays Open)

Wave 2 Test 1c exploratory leg (`H_participation`) on pinned post-#337 base `17dab78b`.
This derivation isolates a strictly finite operational question about report descent and
supplementary channel cardinality: when two finite presentations produce identical transmitted
reports yet admit distinct continuation sets, what minimal supplementary channel restores
continuation-equivalence?

**Interpretive firewall:** This node makes **zero** phenomenal, mind, subjectivity, or
consciousness claims. All interpretive readings remain open inside `OWE-11004`.

## 1. Mathematical Statement

**Claim label: DERIVED (exploratory finite operational slice).** Layer: formal finite report
descent over `Reasoning.ReportDescent` (`DER-13005`).

Let `n, k : Nat`, `transmitted : Fin n -> K` (with `[DecidableEq K]`), and
`allowed : Fin n -> (Fin k -> Bool)` assign each state its boolean predicate of permitted next
continuations over `Fin k`. Define:

- `ContinuationEquiv allowed x y`: `forall u : Fin k, allowed x u = allowed y u`.
- `ContinuationDescends transmitted allowed`: existence of `dec : K -> (Fin k -> Bool)` with
  `dec (transmitted x) u = allowed x u` for all `x, u`.
- `RecoversContinuation transmitted supp allowed`: existence of a joint decoder from
  `(transmitted x, supp x)` (where `supp : Fin n -> Fin m`) recovering `allowed x`.

The Lean module `WitnessedDifference.ResidueRefinement` establishes:

1. **Constructive descent criterion (`continuation_descends_iff_fibre_constant`):**
   `ContinuationDescends transmitted allowed` holds if and only if `transmitted x = transmitted y`
   implies `ContinuationEquiv allowed x y` (established constructively via bounded lookup
   `findContinuation`, zero `Classical.choice`).
2. **Joint supplementary recovery (`recoversContinuation_iff_joint_fibre_constant`):**
   `RecoversContinuation transmitted supp allowed` holds if and only if `transmitted x = transmitted y`
   and `supp x = supp y` together imply `ContinuationEquiv allowed x y`.
3. **Exact pigeonhole channel lower bound (`continuation_channel_lower_bound`):**
   if one transmitted fibre `rho` contains `j` states with pairwise distinct continuation profiles,
   then any recovering supplementary channel `supp : Fin n -> Fin m` satisfies `j <= m`
   (by `ReportDescent.fin_injective_le`).
4. **Concrete `n = 2` and `n = 3` witnesses (`twoState_continuation_recovery_exact_min`,
   `threeState_continuation_recovery_exact_min`):**
   - For `n = 2, k = 2` with constant transmitted report `0` and profiles `[true, false]` vs
     `[false, true]`: `¬ ContinuationDescends`, no `m = 1` channel recovers, and the identity
     `m = 2` (`1`-bit) channel recovers.
   - For `n = 3, k = 2` with constant transmitted report `0` and `3` distinct profiles
     `[true, false]`, `[false, true]`, `[true, true]`: `¬ ContinuationDescends`, no `m < 3`
     channel recovers, and the identity `m = 3` channel recovers.

## 2. Lean 4 Correspondence and Dependencies

Module: `WitnessedDifference.ResidueRefinement` (`fm/lean/WitnessedDifference/ResidueRefinement.lean`).
Dependencies verified via `#print axioms` on all five `DER-15022` theorems: strictly within
`{propext, Quot.sound}` (zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `admit`,
zero `native_decide`).

## 3. Rust Replay and Statement-Mutation Checks

- Kernel: `code/rust/math/information_theory/information/residue_refinement.rs` (`ContinuationTable`,
  `recovers_with_channel`, `audit_minimal_recovery`; exact integers, zero floats, checked lookups
  returning typed `Refused`).
- Finite check suite: `code/rust/checks/checks_g07/tests/test_residue_refinement.rs`
  (`der15022_exploratory_finite_continuation_recovery`: verifies the `n = 2` witness `m_min = 2`,
  the `n = 3` witness `m_min = 3` with exhaustive falsification of all `2^3 = 8` binary
  supplementary channels, and a multi-fibre `n = 5` witness achieving `max_rho d_rho = 3`).
- Lean statement mutation (`code/rust/checks/checks_g09/tests/test_residue_refinement_mutations.rs`):
  `M06` (flipping `¬ ContinuationDescends cont3Transmitted cont3Allowed` to `ContinuationDescends`)
  — rejected by Lean 4.33.0 under `OMEGA_TEST_LEAN_MUTATIONS=1`.

## 4. Terms and Claim Hygiene Summary

Terms: `S0_lean_core_host` only.

1. **What it supports:** In finite operational presentation tables, identical transmitted reports
   can admit distinct allowed continuation sets, continuation-equivalence descends iff
   `allowed` is fibre-constant on `transmitted`, and exact minimum supplementary channel
   cardinality equals the maximum number of distinct continuation profiles inside any transmitted
   fibre (`m_min = 2` on the 2-state witness, `m_min = 3` on the 3-state witness).
2. **What it does not support:** It does not support any phenomenal, experiential, mind, or
   consciousness interpretation (`OWE-11004` stays open), nor does it establish physical dynamics
   or empirical claims about biological or machine observers.
3. **Narrowest defensible claim:** Continuation-equivalence fails to descend whenever a single
   transmitted report fibre contains multiple distinct allowed continuation profiles, and restoring
   it requires a supplementary channel of cardinality at least the maximum fibre profile count.
4. **Next test needed:** Decide in Wave 2 synthesis whether this finite operational continuation
   model should remain an auxiliary `Reasoning.ReportDescent` corollary or connect to explicit
   multi-observer handoff channels in future work, while keeping `OWE-11004` strictly open.
