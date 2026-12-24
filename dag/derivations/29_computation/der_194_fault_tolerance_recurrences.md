---
id: "DER-194"
code: "QCV-FAULT-TOLERANCE-RECURRENCES"
title: "Fault-Tolerance Recurrences: Net-Rate Backlog Dichotomy, Concatenation Threshold Trichotomy, Overhead Growth Criterion and Viability Conjunction over Cleared Denominators"
stage: "07_computation"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
placeholder: "C13"
lean_module: "Computation.FaultToleranceRecurrences"
lean_file: "../../../fm/lean/Math/Computation/FaultToleranceRecurrences.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_fault_tolerance_recurrences_verification.json"
parents:
  - "OWE-01"
children:
  - "OWE-61"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_fault_tolerance_recurrences_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-194: Fault-Tolerance Recurrences: Net-Rate Backlog Dichotomy, Concatenation Threshold Trichotomy, Overhead Growth Criterion and Viability Conjunction over Cleared Denominators

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

In ../../../fm/lean/Math/Computation/FaultToleranceRecurrences.lean (core-only reconstruction of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d:fm/lean/Math/Computation/QcRepairQueue.lean, fm/lean/Math/Computation/QcConcatenation.lean, fm/lean/Sciences/Physics/Quantum/QcSelfObstruction.lean and atlas/ANA-670-MARK-TO-COMPUTATION/papers/computation_proofs.md sections 2.1-2.5; layer formal distinction; the models are declared recurrences, not physics, and nothing is said about any device, code or noise model): all quantities are rationals carried with cleared denominators (Int for the queue, Nat numerator/denominator pairs for the recurrences; core Rat lemmas depend on Classical.choice in Lean 4.33), and limits are explicit bounds (TendsToZero num den: for every Q > 0 eventually Q * num k < den k; Diverges: for every natural B eventually B * den k < num k). Repair queue: q_{t+1} = max 0 (q_t + d) is bounded iff d <= 0 for every start (bounded_iff), exactly linear q_t = q_0 + t d for q_0 >= 0, d >= 0 (backlog_linear; backlog_linear_needs_nonneg_start shows q_0 >= 0 is needed), and positive scaling commutes with it (backlog_scale); with lambda = L/D, mu = Mu/D, g = G/H the scaled drift H L + G Mu - H Mu gives bounded iff H L <= (H - G) Mu (backlog_bounded_iff), no mu >= 0 bounds it when G >= H, H > 0, L > 0 (no_bounded_backlog_if_unit_gain), with mu = kappa r the condition is H L D <= R (H - G) K, which reads as r >= lambda/((1 - g) kappa) only under g < 1, kappa > 0 (supply_bounded_iff, drift form), and with r = 0 the backlog is Q + t H D L (no_supply_linear_growth); a mark budget B with per-round use at least rmin allows T rounds only if T rmin <= B (rounds_le_budget, budget_exhausted). Linear recurrence p_{k+1} = a p_k: p_k = a^k p_0 and p_k >= p_0 for a >= 1, so it does not tend to zero for p_0 > 0 (lin_closed, lin_ge_initial, lin_not_tendsToZero); the pair count a(a-1)/2 is monotone and positive for a >= 2 (pairCount_mono, threshold_decreases_with_repair). Concatenation p_{k+1} = c p_k^2 with c = C/E, p_0 = P/F, r = (C P)/(E F): C num_k = (C P)^(2^k) and E den_k = (E F)^(2^k) (conc_closed); for r <= 1, c p_k <= r^(k+1) (sub_bound); for r <= 1/2, p_k <= (1/2)^(2^k)/c (sub_half_bound); r < 1 gives TendsToZero (sub_tendsToZero); r = 1 gives p_k = 1/c (fixed_point); r >= 1 gives the Bernoulli bound c p_k >= 1 + 2^k (r - 1) (super_bound) and r > 1 gives Diverges (super_diverges; the rational reading needs E, F > 0); the trichotomy (threshold_trichotomy) and TendsToZero iff C P < E F with no further hypothesis (tendsToZero_iff_below_threshold). Level-dependent overhead c_k = C k / E k: num_k = P^(2^k) A_k with A_k = sqRec C 1 k / sqRec E 1 k (concv_eq_amp); for E k > 0, some p_0 > 0 has p_k -> 0 iff A_k <= U^(2^k) for one natural U (threshold_region_iff, region_empty_iff; threshold_region_needs_pos_den shows E k > 0 is needed); the criterion holds for a rational bound c_k <= D = Dn/Dd (ampBounded_of_bounded, with p_k -> 0 for max D 1 * p_0 < 1, the legacy threshold, bounded_overhead_tendsToZero, bounded_overhead_rational_instance at c = 3/2, p_0 = 3/5), for c_k <= A B^(k+1) (ampBounded_of_geom) and for c_k = (k+1)^2 (ampBounded_poly); it fails for c_k >= a b^(2^k) with a = an/ad > 0, b = bn/bd > 1 (dexp_lower, dexp_not_ampBounded, dexp_region_empty; dexp_needs_pos_den shows E k > 0 is needed). Viability: for E k > 0, bounded backlog with supply and a nonempty threshold region holds iff the supply drift condition H L D <= R (H - G) K and the overhead criterion hold (model_viable_iff; no g < 1, kappa > 0 assumed, so this is not the division form); without supply or with unit gain the backlog is unbounded (not_viable_without_supply, not_viable_unit_gain); a profile with p_{k+1} >= c_k p_k^2 stays above the recurrence (level_error_ge) and under a double-exponential overhead does not tend to zero (not_viable_dexp_profile); conversely a profile with p_{k+1} <= c_k p_k^2 stays below it (level_error_le), giving the conditional certificate (conditional_viability) whose hypotheses are jointly met by declared toy numbers (conditional_viability_instance). Differences from the source: cleared denominators instead of Rat; legacy hypotheses 0 <= q0, g < 1, kappa > 0 dropped (drift form) and sign hypotheses of the threshold iff dropped; natural U in place of rational M in AmpBounded (existence, equivalent by rounding up); the trichotomy's first disjunct carries c p_k <= r^(k+1) (exact closed form in conc_closed); level_error_le compares with the exact recurrence, not conc (max C 1); legacy explicit_level, conditional_viability_explicit, sub_strictAnti_step, concv_le_conc_of_bounded and fresh_supply_threshold not carried; the block-size cases (blockExp_le, ampBounded_of_sizes, sizes_not_ampBounded) and sections 2.6-2.7 (QcEntropySink.lean, complex matrices) are not carried. Admissions: S0_lean_core_host; ClearedDenominators (reading Int/Nat statements as the rational ones). OWED: sections 2.6-2.7 trace distance and Bloch decay; the block-size overhead cases.

## §2. Lean Correspondence

Module `Computation.FaultToleranceRecurrences` in `../../../fm/lean/Math/Computation/FaultToleranceRecurrences.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_fault_tolerance_recurrences_verification.json`: 68 theorems, axiom tally Quot.sound, propext: 59; none: 6; propext: 3. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED):

- `bounded_iff`
- `backlog_linear`
- `backlog_scale`
- `backlog_bounded_iff`
- `no_bounded_backlog_if_unit_gain`
- `supply_bounded_iff`
- `no_supply_linear_growth`
- `rounds_le_budget`
- `budget_exhausted`
- `lin_closed`
- `lin_ge_initial`
- `lin_not_tendsToZero`
- `pairCount_mono`
- `threshold_decreases_with_repair`
- `conc_closed`
- `sub_bound`
- `sub_half_bound`
- `sub_tendsToZero`
- `fixed_point`
- `super_bound`
- `super_diverges`
- `tendsToZero_iff_below_threshold`
- `threshold_trichotomy`
- `concv_eq_amp`
- `threshold_region_iff`
- `region_empty_iff`
- `ampBounded_of_bounded`
- `bounded_overhead_tendsToZero`
- `bounded_overhead_rational_instance`
- `ampBounded_of_geom`
- `ampBounded_poly`
- `dexp_lower`
- `dexp_not_ampBounded`
- `dexp_region_empty`
- `level_error_ge`
- `level_error_le`
- `model_viable_iff`
- `not_viable_without_supply`
- `not_viable_unit_gain`
- `not_viable_dexp_profile`
- `conditional_viability`
- `conditional_viability_instance`
- `backlog_linear_needs_nonneg_start`
- `threshold_region_needs_pos_den`
- `dexp_needs_pos_den`

All 68 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`.

Named modelling inputs (hypotheses or declared carriers, not Lean axioms):

- S0_lean_core_host
- ClearedDenominators: Int/Nat numerator-denominator statements read as the stated rational (Q) statements; positive scaling of the queue carried by backlog_scale; the passage from a rational M to a natural U in AmpBounded (existence statement) argued in the module docstring, not formalised

Edges:

- from `OWE-01` (requires_admission): DER-194 names S0_lean_core_host, provided by OWE-01.
- to `OWE-61` (motivates_bridge, OWED or OPEN): Noisy-history trace-distance contraction and qubit Bloch decay need complex matrices. the rational recurrences are carried; trace-distance decay needs complex matrices.

## §4. Legacy Differences and Falsification Boundary

Carrier: cleared denominators (Int for the queue, Nat numerator/denominator pairs for the recurrences) instead of Rat, because core Lean 4.33 Rat lemmas and grind depend on Classical.choice; statements are over Q only. Limits restated as explicit bounds (TendsToZero with 1/Q, Diverges with natural B). Hypotheses dropped as unneeded: 0 <= q0 in the queue dichotomy, all sign/size hypotheses in the concatenation iff and trichotomy (the rational reading needs E, F > 0, notably for super_diverges, whose E*F = 0 case is a pair-sequence artefact); backlog_linear needs 0 <= d not 0 < d; sub_bound and super_bound need r <= 1 and r >= 1. Supply and viability (supply_bounded_iff, model_viable_iff, conditional_viability) are in drift form H L D <= R (H - G) K, dropping the legacy q0 >= 0, g < 1, kappa > 0; this reads as r >= lambda/((1 - g) kappa) only under g < 1, kappa > 0. Added: E k > 0 for the overhead criterion and the double-exponential case (countermodels threshold_region_needs_pos_den, dexp_needs_pos_den), y k > 0 for error profiles. AmpBounded uses a natural U (an existence statement, equivalent over Q by rounding up); the bounded-overhead statements use a rational bound Dn/Dd and the legacy threshold max(D,1) p_0 < 1, so they are not weaker than the legacy. Changed forms: the trichotomy's first disjunct carries c p_k <= r^(k+1) instead of the exact c p_k = r^(2^k) (which is conc_closed); level_error_le compares the profile with the exact recurrence sqRec C rather than with conc (max C 1). Not carried: fresh_supply_threshold (its iff is supply_bounded_iff, its other conjunct trivial), capacity_threshold, explicit_level, conditional_viability_explicit, sub_strictAnti_step, concv_le_conc_of_bounded, blockExp_le, ampBounded_of_sizes, sizes_not_ampBounded, and QcEntropySink.lean (atlas 2.6-2.7, complex matrices), which stays owed.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_fault_tolerance_recurrences_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
