---
id: "DER-157"
code: "PFP-DETECTOR-ADMISSION-LEMMAS-A-B-C"
title: "Detector Admission Lemmas: Panel Screening, Two-Signal Tables and the Cleared-Denominator Hill Gate"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.DetectorAdmissionLemmas"
lean_file: "fm/lean/WitnessedDifference/DetectorAdmissionLemmas.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_detector_admission_lemmas_verification.json"
parents:
  - "OWE-01"
  - "DER-41"
  - "DER-01"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/tests/test_detector_admission_lemmas_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-157: Detector Admission Lemmas: Panel Screening, Two-Signal Tables and the Cleared-Denominator Hill Gate

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification. A declared decision table and a declared screening rule are fixed, and their formal consequences are derived. It is not a claim about any deployed system, not a statement that any detector is correct, and not a performed witnessing.

The module has three parts, named after the source's Lemmas C, A and B.

**Screening (Lemma C).** `P` (screened) and `E` (executed) are `Bool` predicates on a type `U`; a panel is a list `S : List U`.

1. Screening is sound for every panel iff `E x = true → P x = true` pointwise.
2. Screening never rejects a harmless rule for any panel iff `P x = true → E x = true` pointwise.
3. Both hold iff `E = P` pointwise.
4. On the self panel (`E = P = d`) the Bool gate equals the Prop statement, and a panel is admitted iff it has zero false positives.
5. Negative fixture: a screen that keys on a name admits a one-record panel on which the executed predicate fires once.

**Two-signal tables (Lemma A).** Signal 1 is present iff a match count `m ≥ 1`. Signal 2 is absent or present at one of four severities. Two tables are defined: the superseded baseline of the source paper (`gateBaseline`) and the current gate (`gateCurrent`).

6. The tables differ exactly on the cell "Signal 1 absent, Signal 2 present at high or critical severity".
7. For a derived Signal 2 `g(m)`, the decision at `m` matches is an explicit function of `m`. The outcome DIAGNOSTIC_ONLY is reachable under the baseline iff some `m ≥ 1` has `g m` absent or `g 0` is present at low or medium severity; under the current table iff some `m ≥ 1` has `g m` absent or `g 0` is present at any severity.
8. If Signal 2 is present iff `m ≥ 1`, at one severity, exactly two outcomes occur: TOLERATED and the both-present outcome.

**Threshold gate (Lemma B).** With natural `p, q, K, n, S`, the gate at threshold `t = p/q` fires when `p·(K^n + S^n) ≤ q·S^n` (a Hill-type gate with denominators cleared).

9. For `p ≤ q` it fires iff `p·K^n ≤ (q − p)·S^n`. At `t = 1/2` and `n ≥ 1` it fires iff `K ≤ S`. At `t = 0` it always fires; at `t = 1` with `K > 0`, `q > 0` it never fires. It is monotone in `S`.
10. **Bounded-sensor bound and minimum.** Task: reach the threshold (the sum of the signals at least `T`; or the gate at `t = 1/2` firing on the sum). Comparison class: lists of naturals with every entry at most `u`. Cost measure: the number of positive entries (`posCount`). Lower bound: `T ≤ posCount · u`; at `t = 1/2` with `n ≥ 1`, `K ≤ posCount · u`, that is, `⌈K/u⌉ ≤ posCount`. Attainment at `t = 1/2`: `⌈K/u⌉` copies of `u` fire the gate, for `u > 0` and every `n`. So at `t = 1/2` this is a minimum over that class. For other thresholds only the sum bound is carried.

## §2. Derivation

Step 1 (screening). `sound_all_iff`: `(∀ S, soundOn P E S) ↔ (∀ x, E x = true → P x = true)`. `never_rejects_all_iff`: `(∀ S, keepsHarmless P E S) ↔ (∀ x, P x = true → E x = true)`. `both_all_iff`: both iff `∀ x, E x = P x`. `admitBool_iff`: `admitBool d S = true ↔ admits d S`. `self_panel_zero_false_positives`, `zero_false_positives_iff_admitted` (`falsePositives d S = 0 ↔ admits d S`), `self_panel_sound` (`soundOn d d S`). Fixture: `name_screen_admits`, `name_screen_fires_once`, `name_screen_not_sound`, `name_screen_violates_implication`.

Step 2 (the two tables). `tables_differ_iff`: `gateBaseline a o ≠ gateCurrent a o ↔ (a = false ∧ ∃ s, o = some s ∧ isSevere s = true)`. `tables_agree_off_cell` is the contrapositive reading. `tables_differ_example`: at `(false, some critical)` the baseline gives defensive lockdown and the current table gives diagnostic only.

Step 3 (Lemma A). `derived_decision_zero`: `derived tbl g 0 = tbl false (g 0)`. `derived_decision_pos`: for `0 < m`, `derived tbl g m = tbl true (g m)`. `lemma_a_reach_baseline`: `(∃ m, derived gateBaseline g m = .diagnosticOnly) ↔ ((∃ m, 0 < m ∧ g m = none) ∨ (∃ s, g 0 = some s ∧ isSevere s = false))`. `lemma_a_reach_current`: the same with `gateCurrent` and second disjunct `∃ s, g 0 = some s`. `lemma_a_two_outcomes_current`, `lemma_a_two_outcomes_baseline`: with `sameSeverity σ`, every decision is tolerated or `bothOutcome σ`, both occur (at `m = 0` and `m = 1`), and `bothOutcome σ ≠ .tolerated`; the current-table form adds `bothOutcome σ ≠ .diagnosticOnly`.

Step 4 (threshold equivalences). `hill_iff_difference` (`p ≤ q`): `hillFires p q K n S ↔ p * K ^ n ≤ (q - p) * S ^ n`. `hill_half_iff` (`1 ≤ n`): `hillFires 1 2 K n S ↔ K ≤ S`. `hill_zero_threshold`: `hillFires 0 q K n S`. `hill_one_threshold_never` (`0 < q`, `0 < K`): `¬ hillFires q q K n S`. `hill_monotone` (`p ≤ q`, `S ≤ S'`). These are equalities of predicates, not minima.

Step 5 (sensors). `hill_one_sensor_suffices`: if some `x ∈ xs` has `K ≤ x` then `hillFires 1 2 K n xs.sum`. `hill_one_sensor_every_threshold` (`p ≤ q`): if some `x ∈ xs` fires the gate alone, the sum fires it. This is conditional; at `t = 1` with `K > 0` its hypothesis cannot hold.

Step 6 (the bound and the minimum). `sum_bounded_count`: `(∀ x ∈ xs, x ≤ u) → T ≤ xs.sum → T ≤ posCount xs * u`. `hill_half_bounded_count` (`1 ≤ n`): if every entry is at most `u` and `hillFires 1 2 K n xs.sum`, then `K ≤ posCount xs * u`. `hill_half_count_minimum`: under the same hypotheses, `(K + u - 1) / u ≤ posCount xs`. `hill_half_count_attained` (`0 < u`): the list of `(K + u - 1) / u` copies of `u` fires the gate at `t = 1/2`, has every entry at most `u`, and has exactly that many positive entries.

Step 7 (fixtures). `bounded_count_needs_cap`: `5 ≤ [10].sum ∧ ¬ (5 ≤ posCount [10] * 3)`; the cap `u` is used. `bounded_count_one_fewer_fails`: no single `x ≤ 3` fires `hillFires 1 2 5 1`. `bounded_count_two_reach`: `[3, 2]` fires it. `zero_padding_separates_counts`: the count is of positive entries, not of list length. `hill_iff_needs_p_le_q`, `hill_half_needs_positive_exponent`, `hill_one_needs_positive_K`: the hypotheses `p ≤ q`, `n ≥ 1` and `K > 0` are each used.

## §3. Lean Correspondence

Module `WitnessedDifference.DetectorAdmissionLemmas` in `fm/lean/WitnessedDifference/DetectorAdmissionLemmas.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_detector_admission_lemmas_verification.json`: the receipt records 42 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 14; none: 22; propext: 6. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 42 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `sound_all_iff`
- `never_rejects_all_iff`
- `both_all_iff`
- `admitBool_iff`
- `self_panel_zero_false_positives`
- `zero_false_positives_iff_admitted`
- `self_panel_sound`
- `tables_differ_iff`
- `tables_agree_off_cell`
- `tables_differ_example`
- `derived_decision_zero`
- `derived_decision_pos`
- `lemma_a_reach_baseline`
- `lemma_a_reach_current`
- `lemma_a_two_outcomes_current`
- `lemma_a_two_outcomes_baseline`
- `hill_iff_difference`
- `hill_half_iff`
- `hill_zero_threshold`
- `hill_one_threshold_never`
- `hill_one_sensor_suffices`
- `hill_monotone`
- `hill_one_sensor_every_threshold`
- `sum_bounded_count`
- `hill_half_bounded_count`
- `hill_half_count_attained`
- `hill_half_count_minimum`
- `bounded_count_needs_cap`
- `bounded_count_one_fewer_fails`
- `bounded_count_two_reach`
- `zero_padding_separates_counts`
- `name_screen_admits`
- `name_screen_fires_once`
- `name_screen_not_sound`
- `name_screen_violates_implication`
- `hill_iff_needs_p_le_q`
- `hill_half_needs_positive_exponent`
- `hill_one_needs_positive_K`

Supporting statements bound to the node: `mem_le_sum`, `sum_le_posCount_mul`, `replicate_sum`, `replicate_posCount`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `DER-41` (extends_to): Sits beside the parent without importing it; adds the finite screening iff, two-signal tables and cleared-denominator Hill gate.
- from `DER-01` (extends_to): sound_all_iff has the shape of PrimitiveDifference.universal_soundness_iff_entails_irrefl; cited, not imported.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction from PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`: `education/004_oepfp/lean4/ThymusScreening.lean` (read for the statements only; the header says it was never rebuilt at Lean 4.33); `papers/pfp/003_pfp_host_admitted_failure_detectors/paper.md` Appendix A.1 to A.5 (Lemma C is A.4); `papers/pfp/publication/author_review_2026_10_23/003/code/detector_lemmas.py`; `wiki/EIS-Two-Signal-Gate.md` and `eis/domain/danger_gate.py` (the current table). The module has no import. The errata list of PR #69 (`dag/derivations/integration/tfqm_pfprust_2026-11-11/ERRATA.md`) was searched for this node's subject and has no entry on it.

Differences from the source, as recorded: both tables are carried and their difference is located; Lemma A part 2 for the current table drops the low-or-medium restriction, because the correct condition for that table differs; the bare statement "the decision depends on `m` alone" is replaced by the explicit function of `m`; Lemma B is a cleared-denominator natural-number statement for integer `n ≥ 1`, not the real-valued one; Signal 2 is `Option Severity` with four severities; `g` is an arbitrary function on all of `Nat`, where the source checks enumerate.

Named modelling inputs (not Lean axioms): `Bool`-valued predicates supplied; panels as lists; the supplied severity scale; the match count as a `Nat`; `Nat` scaling (nonnegative rationals by a common denominator; `q = 0` is admitted by the statements, and `t = p/q` should be read only for `q > 0`); natural exponent only.

The edges from DER-41 and DER-01 record a shared shape; neither is imported.

## §6. Limits and What Is Not Claimed

- The minimum of step 6 is at `t = 1/2` only. For other thresholds only `T ≤ posCount · u` is carried; the exact ceiling form for `t ≠ 1/2` is OPEN.
- Existence of a single firing value for each `p < q` is not carried; `hill_one_sensor_every_threshold` assumes one.
- No theorem states scale invariance of the cleared-denominator form.
- OPEN/OWED, as recorded: the second half of Lemma B part 2 (needs roots); the source's default exponent 5/2 and any non-integer exponent stay prose claims; the real-valued Hill inequality; the Signal 2 independence check and producer whitelist; the Python enumerations.
- Not claimed: that either table is the right one; any statement about a deployed detector; any biological reading of the screening or of the Hill form.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
