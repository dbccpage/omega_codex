---
id: "DER-144"
code: "H3V-FEEDBACK-RECORD-COST"
title: "Pair-Level Feedback Cost with a Record of Leftovers: Potential Parity, Exact Change Minimum, No Fall on Shortest Runs and Exchange Symmetry"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.FeedbackRecordCost"
lean_file: "fm/lean/WitnessedDifference/FeedbackRecordCost.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_feedback_record_cost_verification.json"
parents:
  - "DER-99"
  - "DER-70"
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
children:
  - "DER-145"
  - "OWE-26"
  - "OWE-35"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_feedback_record_cost_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-144: Pair-Level Feedback Cost with a Record of Leftovers: Potential Parity, Exact Change Minimum, No Fall on Shortest Runs and Exchange Symmetry

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification. The module states an exact change count on a finite change system. It is not a formal distinction between objects, not a structural obstruction and not a performed witnessing.

**The model.** A state `RSt` is a state `st` of DER-88 (`n` terms, a list of atoms `x q y` with `q ∈ {r, s}`) together with a record `L : List (Nat × Nat)` of leftover pairs. The record does not name a relation. There are five changes (`Step16`): add a term; add a direct assertion between present terms; remove an asserted atom `x q y`, which records the pair `(x, y)`; admit a recorded pair `(x, y)` as an assertion `x q y` of either relation, which lowers the record by one; identify two terms, applied to the assertions and to the record (sum reading: every pair is kept). `Reach16 s t k` is a run of `k` changes. Two counts:

    potential s = s.st.size + 2 · |s.L|        mass s = #assertions + #recorded.

List order is data: states are compared as lists.

**What is derived.**

1. Every change of a well-formed state projects to a change of DER-88 on the underlying state, an admission projecting to a direct addition.
2. Every change moves the potential by exactly one (up for a term, a direct assertion and a removal; down for an admission and an identification). So the length of a run from the empty state has the parity of the potential reached.
3. **The minimum.** Task: reach the well-formed state `g` itself from the empty state `empty16`. Comparison class: every run of the five changes. Cost measure: the number of changes. Value: `g.potential`.
4. A run of that length counts no fall: it has no admission and no identification.
5. Admission is not cheaper: the state `ara16` (one term, one assertion) is reached in 2 changes and no fewer; a 4-change route through `leftOne` ends in an admission; every length-2 run counts no fall.
6. On a well-formed state, the size of the underlying state is the fewest changes iff the record is empty. Witness: `leftOne` has size 1 and costs 3.
7. Remove-then-admit into the same relation returns the state up to list order; into the other relation it differs from the start and from the direct addition.
8. Exchanging the two relations is a symmetry of runs, potential and mass. No change lowers the mass.

## §2. Derivation

Step 1 (projection). `step16_proj`: `Step16 s t → s.WF → Step s.st t.st`. `reach16_proj`: the same for runs, with the same length. The target is the `Step` of DER-88, not the step of `AdmissionCount`.

Step 2 (potential). `step16_potential_step`: `t.potential = s.potential + 1 ∨ t.potential + 1 = s.potential`, for every state (no well-formedness is used). `run_length_parity`: `Reach16 empty16 g k → (g.potential + k) % 2 = 0`.

Step 3 (the minimum). `fewest_changes16_lower`: `Reach16 empty16 g k → g.potential ≤ k`. `reach16_by_additions` (`g.WF`): `Reach16 empty16 g g.potential`, by the additions of the underlying state and then one addition and one removal per recorded pair. `fewest_changes16` (`g.WF`): `IsMin (Reach16 empty16 g) g.potential`, with `IsMin` of DER-99.

Step 4 (shortest runs). `ReachD s t k d` is a run of `k` changes with `d` falls. `no_fall_on_shortest`: `ReachD empty16 g k d` with `k = g.potential` gives `d = 0`. `shortest_run_has_no_fall`: a run of length `g.potential` is a `ReachD … 0`.

Step 5 (admission). `admission_not_cheaper`:

    IsMin (Reach16 empty16 ara16) 2
      ∧ (Reach16 empty16 leftOne 3 ∧ Step16 leftOne ara16 ∧ Reach16 empty16 ara16 4)
      ∧ ∀ k d, ReachD empty16 ara16 k d → k = 2 → d = 0.

Step 6 (size against cost). `size_is_cost_iff_empty_record` (`s.WF`): `IsMin (Reach16 empty16 s) s.st.size ↔ s.L = []`. `size_not_cost_off_empty_record`: `leftOne.st.size = 1`, `IsMin (Reach16 empty16 leftOne) 3`, and the size is not the minimum.

Step 7 (remove then admit). `Alike` compares states up to `List.Perm` of both lists. `remove_admit_same` (`a ∈ s.st.A`): `Alike ((s.remove a).admitLeftover a.q a.x a.y) s`. `remove_admit_other_not_start`: admitting into `a.q.other` is not `Alike` to `s`, with no hypothesis. `remove_admit_other_not_direct_after`: it is not `Alike` to the direct addition made after the removal, with no hypothesis. `remove_admit_other_not_direct` (`a ∈ s.st.A`): it is not `Alike` to the direct addition made to the start state; `other_direct_needs_membership` shows that hypothesis is used.

Step 8 (symmetry and mass). `swap_swap`: `s.swap.swap = s`. `ara16_swap_ne`: the exchange is not the identity. `exchange_symmetry`: `Reach16 empty16 g k` gives `Reach16 empty16 g.swap k`, equal potential, equal mass and equal record. `step16_mass_le`: `Step16 s t → s.mass ≤ t.mass`.

Step 9 (negative fixtures). `nonwf_record_not_reached`: a record on a term that is not there is not well formed and not reached. `nonwf_assertion_not_reached`: an assertion on an absent term, with empty record, is not well formed and its size is not a minimum. Both clauses of well-formedness are used.

## §3. Lean Correspondence

Module `WitnessedDifference.FeedbackRecordCost` in `fm/lean/WitnessedDifference/FeedbackRecordCost.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_feedback_record_cost_verification.json`: the receipt records 56 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 32; none: 16; propext: 8. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 56 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `step16_proj`
- `reach16_proj`
- `step16_potential_step`
- `run_length_parity`
- `fewest_changes16`
- `reach16_by_additions`
- `fewest_changes16_lower`
- `no_fall_on_shortest`
- `shortest_run_has_no_fall`
- `admission_not_cheaper`
- `size_is_cost_iff_empty_record`
- `size_not_cost_off_empty_record`
- `remove_admit_same`
- `remove_admit_other_not_start`
- `remove_admit_other_not_direct_after`
- `remove_admit_other_not_direct`
- `other_direct_needs_membership`
- `exchange_symmetry`
- `swap_swap`
- `ara16_swap_ne`
- `step16_mass_le`
- `nonwf_record_not_reached`
- `nonwf_assertion_not_reached`

Supporting statements bound to the node: `reach16_trans`, `reach16_single`, `step16_wf`, `reach16_wf`, `addStep_embed`, `addReach_embed`, `step_embed`, `rise16_step`, `fall16_step`, `step16_rise_or_fall`, `rise16_potential`, `fall16_potential`, `reach16_potential_le`, `reach16_potential_parity`, `empty16_potential`, `reach16_record`, `result16_iff`, `reachD_reach`, `reach_reachD`, `reachD_potential`, `leftOne_wf`, `ara16_wf`, `leftOne_potential`, `ara16_potential`, `leftOne_admit`, `ara16_even_runs`, `potential_of_empty_record`, `map_partner_del`, `swap_step`, `swap_reach`, `potential_swap`, `mass_swap`, `reach16_mass_le`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03), `M3_step_history_dynamics` (OWE-04).

Edges:

- from `DER-99` (derives): Imports TwoRelationChangeCost: IsMin, isMin_unique, addReach_state, and through it the PairExcessCost state, steps, size and del.
- from `DER-70` (extends_to): Sits beside AdmissionCount without importing it; adds the pair-level record, per-change potential and the exact minimum on a list carrier; the map to its totals is not carried.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-03` (requires_admission): The module states an exact minimum of a change count (potential) as an additive cost target.
- from `OWE-04` (requires_admission): The module works over step histories (runs of changes) of the declared change system.
- to `DER-145` (derives; DERIVED): imports WitnessedDifference.FeedbackRecordCost (same wave) and builds on its declarations
- to `OWE-26` (motivates_bridge; OWED): The cost module carries the mass monotonicity that gives necessity only.
- to `OWE-35` (motivates_bridge; OWED): The record-state change minimum is carried without any map to the aggregate totals.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, `lean4/Sixteenth/{State,Step,Cost,Reach,Compare}.lean`. The source is over Mathlib `Finset`, `Function.update` and `Classical`; the header states nothing is copied. The module imports `WitnessedDifference.TwoRelationChangeCost` (DER-99) and through it the carrier of DER-88.

Differences from the source, as recorded: list carrier in place of `Finset` multiplicity maps; the potential statements need no well-formedness; `remove_admit_same` is stated up to `List.Perm`; size-is-cost is an iff over all well-formed states, which is stronger than the source's one direction; the source's `admission_costs_three` is reworded. The source prose says "costs three"; its formal statement gives 2 against a four-change route, and that is what is carried. No statement here says "costs three" about `ara16`; `leftOne` itself costs 3.

Named modelling inputs without a catalogue key (not Lean axioms): the record as a list of pairs (reading C-R1 of the source); admission as a fourth kind of assertion addition; the sum reading of identification on the record; the relations as the type `Rel`; list order as data.

## §6. Limits and What Is Not Claimed

- The minimum is for reaching the state with exactly those two lists, by the five declared changes at unit cost, from the empty state.
- `step16_mass_le` gives a necessary condition for reachability only. Sufficiency of the carrying criterion is owed (OWE-26).
- OPEN/OWED, as recorded: a map from `RSt` to the aggregate totals of `AdmissionCount` (OWE-35; `AdmissionCount` is not imported); the source's reachability results after the minimum (cycles, unbounded admit-remove, `results_pair16`, the empty state never returned to); the comparison fixtures `twoBoth16` and `clearing_is_a_kind16`.
- Not claimed: any reading of the record as memory, feedback in a physical system, or entropy.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
