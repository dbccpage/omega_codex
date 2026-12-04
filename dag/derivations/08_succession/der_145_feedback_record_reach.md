---
id: "DER-145"
code: "H3V-FEEDBACK-RECORD-REACH"
title: "Feedback Record Reachability: One-Way Fixtures, Two-Change Cycles with Unbounded Runs, and Results Free of the Record"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.FeedbackRecordReach"
lean_file: "fm/lean/WitnessedDifference/FeedbackRecordReach.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_feedback_record_reach_verification.json"
parents:
  - "DER-70"
  - "DER-144"
  - "OWE-01"
  - "OWE-04"
children:
  - "OWE-26"
  - "OWE-35"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_feedback_record_reach_mutations.rs"
ledger_rows:
  - "N27"
  - "N28"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-145: Feedback Record Reachability: One-Way Fixtures, Two-Change Cycles with Unbounded Runs, and Results Free of the Record

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification.

Carrier: the record state `RSt` of `FeedbackRecordCost` (DER-144): a two-relation state (a term
count `n` and a list of atoms `q x y`) together with a record `L`, a list of leftover pairs.
`Step16` has five kinds of change: add a term, add an assertion, remove an assertion (which
records its pair), admit a recorded leftover as an assertion, identify two terms.
`Reach16 s t k` is a run of `k` changes. `mass s = |assertions| + |record|`.

In plain English: on a state that keeps a record of what it removed,

1. reachability is one-way in a place where it is two-way without the record: `oneTerm16` reaches
   `ara16` (one term, `0 r 0`) in one change, and `ara16` never reaches `oneTerm16`, although on
   the state without a record `ara` does reach the one-term state;
2. every state with a term, and every state with an assertion, returns to itself in exactly two
   changes, so runs of length `2k + j` exist for every `k` whenever one of length `j` does;
3. the empty state has no cycle and is never returned to;
4. forgetting the record, the results from empty are exactly the results of the state without a
   record, and any two pair lists with any record on the same terms make a result.

## §2. Derivation

One-way. `oneTerm16_mass` (0), `ara16_mass` (1), `oneTerm16_add`, `ara_remove`. The mass never
falls along a run (`reach16_mass_le`, a theorem of DER-144's module, cited). Hence
`no_run_ara16_to_oneTerm16 : forall k, not (Reach16 ara16 oneTerm16 k)`.
`has_term_criterion_fails16`: on the underlying states `Reach ara16.st oneTerm16.st k` holds for
some `k`, so "has a term" does not characterise reachability on `RSt`. `one_way16` joins the two.

Two-change cycles. Three routes:
- add a term then identify it away: `map_eq_self`, `glue_fresh`, `addTerm_identify` (needs `WF`),
  `cycle2_term_route`;
- remove the head assertion then admit the leftover it recorded: `cycle2_assert` (exact return),
  and for any state with an assertion `cycle2_of_assertion`;
- record only: `cycle2_record`.
`cycle2_term : 0 < s.st.n -> Reach16 s s 2` picks a route by cases and needs no well-formedness.
`cycles16`: a 2-cycle gives `Reach16 s s (2 k)`. `unbounded_term`, `unbounded_assert`:
`Reach16 s t j -> Reach16 s t (2 k + j)`. `ara16_cycles`.

Negative fixtures: `add_remove_ne16` (add an assertion then remove it is not a cycle: the record
grows); `term_cycle_route_needs_wf` (the add-term route fails on a state that is not well formed;
this concerns the route only, `cycle2_term` still holds).

Empty state. `step16_n_pos`, `step16_from_empty`, `reach16_from_term`, `reach16_from_empty`
(from empty you are at empty or have a term), `no_return_to_empty16`, and
`no_cycle_at_empty16 : forall k, 0 < k -> not (Reach16 empty16 empty16 k)`.

Results. `ofSt_wf_iff`; `results_ninth_iff16 : (exists k, Reach16 empty16 (ofSt g) k) <->
(exists k, Reach empty g k)`; `results_pair16` (pair lists `Pr`, `Ps` and record `L` with all
entries below `n` give a reachable state); instance `results_pair16_instance`. That a state is a
result iff it is well formed is `result16_iff` of DER-144's module, cited.

## §3. Lean Correspondence

Module `WitnessedDifference.FeedbackRecordReach` in `fm/lean/WitnessedDifference/FeedbackRecordReach.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_feedback_record_reach_verification.json`: 31 theorems, axiom tally Quot.sound, propext: 20; none: 7; propext: 4. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 31 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`oneTerm16_mass`, `ara16_mass`, `oneTerm16_add`, `ara_remove`, `no_run_ara16_to_oneTerm16`, `has_term_criterion_fails16`, `one_way16`, `map_eq_self`, `glue_fresh`, `addTerm_identify`, `cycle2_term_route`, `cycle2_assert`, `cycle2_record`, `cycle2_term`, `cycle2_of_assertion`, `cycles16`, `unbounded_term`, `unbounded_assert`, `ara16_cycles`, `add_remove_ne16`, `term_cycle_route_needs_wf`, `step16_n_pos`, `step16_from_empty`, `reach16_from_term`, `reach16_from_empty`, `no_return_to_empty16`, `no_cycle_at_empty16`, `ofSt_wf_iff`, `results_ninth_iff16`, `results_pair16`, `results_pair16_instance`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_feedback_record_reach_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M3_step_history_dynamics`.

Edges:

- from `DER-70` (extends_to): the aggregate analogue of mass monotonicity; this module adds one-way reachability, cycles and results on the pair-level state with a record, without importing AdmissionCount.
- from `DER-144` (derives): imports WitnessedDifference.FeedbackRecordCost (same wave) and builds on its declarations
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-04` (requires_admission): States, changes and runs form a step-history system.
- to `OWE-26` (motivates_bridge): The reachability module carries one-way fixtures and the empty-source case but not reachability between two arbitrary states.
- to `OWE-35` (motivates_bridge): One-way reachability on the record state uses the mass bound, with the aggregate analogue cited and not imported.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of H3V7N5QF@e38945d `lean4/Sixteenth/Reach.lean`
and `State.lean`.

Differences recorded in the node: a list carrier in place of Finset multiplicity maps;
`cycle2_assert` is stated for the head assertion with exact return, covering every state with an
assertion; `results_pair16` is over pair lists; the empty-state facts are added.

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: the record as a list of pairs (reading
  C-R1); admission as a fourth kind of assertion addition; the sum reading of identification on
  the record; relations as `Rel`; list order as data.
- No minimum is stated in this module (the fewest-changes minimum is DER-144).
- Reachability between two arbitrary record states is not characterised. Necessity through the
  mass is carried; sufficiency of the carrying criterion is OWE-26. `reach16_admit_all` (admitting
  every leftover reaches an empty-record state) is not carried.
- No map from record states to the aggregate totals of DER-70 is carried (OWE-35); the aggregate
  analogue `AdmissionCount.every_run_mass_monotone` is cited, not imported.
- The exchange reachability results of the source are not carried.
- The existence of arbitrarily long runs is about the specification. It is not a statement that
  such runs are performed.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
