---
id: "DER-188"
code: "COMP-DIAGONAL-HALTING-OBSTRUCTION"
title: "Diagonal Halting Obstruction for Declared Program Systems, Class-Relative Transport, and the Normal-Form Reach Bridge"
stage: "07_computation"
status: "DERIVED"
status_detail: "DERIVED_CONDITIONALLY"
placeholder: "C06"
lean_module: "Computation.DiagonalHalting"
lean_file: "../../../fm/lean/Math/Computation/DiagonalHalting.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_diagonal_halting_verification.json"
parents:
  - "OWE-55"
  - "OWE-01"
  - "DER-182"
  - "DER-108"
  - "DER-17"
  - "DER-187"
children:
  - "OWE-57"
  - "OWE-63"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_diagonal_halting_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-188: Diagonal Halting Obstruction for Declared Program Systems, Class-Relative Transport, and the Normal-Form Reach Bridge

## §1. Mathematical Statement

**Claim label: CONDITIONAL on fixed_interpreter_in_rewriting_model (OWE-55).** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

DERIVED_CONDITIONALLY: In ../../../fm/lean/Math/Computation/DiagonalHalting.lean (core-only reconstruction of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d:fm/lean/Studies/GenesisCompUniv.lean, fm/lean/Authorization/AuthIncompleteness/GlobalLift.lean and fm/lean/Authorization/AuthIncompleteness/MathlibBridge.lean, atlas computation_proofs.md sections 1.7, 1.8, 3.1; layer structural obstruction, conditional, no concrete machine model): for a declared program system (codes, inputs, a halting predicate halts : Code -> Input -> Prop, a coding quote of codes as inputs) and a declared class of allowed Bool deciders, the diagonal premise is Realises (every allowed predicate g on codes is a row c |-> halts e (quote c) of some code e, rows as in DER-108). Headlines: under Realises and closure of the class under the flipped diagonal diagFlip not of allowed pair deciders, no allowed pair decider is correct even only on quoted codes (QuotedDecides), and only this two-argument form is derived from the imported diagFlip_ne_row of DER-108 (pair_halting_no_allowed_decider); the self form uses its own two-line diagonal: under Realises and closure under negation no allowed decider decides self-halting halts e (quote e) (self_halting_no_allowed_decider). Each premise is needed: a one-code always-halting system with the full class meets both closures, fails Realises and has deciders of both forms (unit_full_countermodel, unit_full_not_realises, unit_system_decided, unit_system_pair_decided; unit_system_not_realises for a one-element class); a system halting exactly on input true with classes {id} and {fun _ c => c} meets Realises, fails negation closure and diagonal closure, and has allowed deciders of both forms (row_system_self_countermodel, row_system_pair_countermodel, built from row_system_realises, row_system_not_neg_closed, row_system_not_diag_closed, row_system_decided, row_system_pair_decided). Nonvacuity and class-relativity: a two-code system meets Realises and negation closure for the constant deciders, so no constant decider decides its self-halting, while fun e => !e outside the class does (bool_system_realises, bool_system_neg_closed, bool_system_no_const_decider, bool_system_decided_outside_class). The intermediate PointwiseDiagonal (every allowed d has a code e with self-halting iff d e = false) is pointwise the statement that d does not decide self-halting and is classically equivalent to the conclusion; it is a lemma (pointwise_diagonal_of_realises, no_decider_of_pointwise_diagonal), not an admission. Class-relative transport (AUTHF, restated): if h x <-> valid (m x) and allowed validity deciders precompose with m into the allowed source class, no allowed source decider gives no allowed validity decider (total_decider_pullback, no_decider_transport); closure is needed (transport_needs_closure_fixture) and the iff is needed (transport_needs_iff_fixture); transport along e |-> (e, quote e) gives two-argument halting (pair_halting_no_allowed_decider_of_self). Rewriting bridge: NFReach R w is some irreducible word (Computation.Rewriting Irreducible) Reach-able from w; nfReach_no_allowed_decider is the transport theorem applied with valid := NFReach R and m := s and uses nothing specific about Reach or Irreducible beyond the simulation iff hp x <-> NFReach R (s x) (the C05 simulation shape, a hypothesis); it holds verbatim for any predicate on words. Under the owed admission fixed_interpreter_in_rewriting_model (Realises, negation closure, the simulation iff SelfHalts e <-> NFReach R (s e), and closure of the word class under the start map; it states no undecidability) NFReach R has no allowed decider (nfReach_undecidable_of_fixed_interpreter). Fixtures: no rules makes NFReach decided by the constant true (empty_rules_nfReach_decided); a toy instance with one looping rule over Unit marks meets the owed admission for constant deciders while fun w => w.isEmpty decides NFReach (bool_fixed_interpreter_fixture, loop_nfReach_iff, loop_rules_nfReach_decided_outside_class). The start-map and simulation parts of the owed admission are each needed for its conclusion (o05_start_closure_needed: full word class, start-map closure fails, isEmpty decides; o05_sim_needed: no rules, the simulation iff fails, the constant true decides). The composition with C05 (its halts_iff supplies the simulation part for Rules M) is not stated in this module, which does not import C05, and is left to integration; NFReach, the bridge and the transport are universe-polymorphic in the mark and carrier types, ProgramSystem has Code and Input in Type. Differences from the source: the legacy fixes Mathlib's Computable class and Nat.Partrec.Code, fixes an input n and varies the code, and discharges the diagonal by the imported ComputablePred.halting_problem; here system and class are abstract, the self form uses self-application on quote e, and the diagonal content is the explicit premise Realises plus a closure; the legacy computable_closed_under_computable_reduction is not carried (closure is the hypothesis hclos); the legacy TM0 simulation iff is a hypothesis; the finite-marks statements, the TM2 output form and halting_transport_instance are not carried. Relation to DER-17: diagonal_non_exhaustion is the evaluator form of the same diagonal, cited and not imported. No minimum or lower bound is claimed. Admissions: Lean core host, Realises with negation or diagonal closure, closure of the word class under the start map. OPEN/OWED: fixed_interpreter_in_rewriting_model (O05), a program system over the rewriting model meeting these premises and the simulation iff, which TFQM obtains from Mathlib's Partrec and the TM2 to TM1 to TM0 compilers. The obstruction is relative to the declared class of allowed deciders: bool_fixed_interpreter_fixture meets the owed bundle with constant deciders while isEmpty decides the predicate outside that class. Reading it as non-computability of normal-form reach needs the computable-class bridge (OWE-63); it is not unconditional undecidability.

## §2. Lean Correspondence

Module `Computation.DiagonalHalting` in `../../../fm/lean/Math/Computation/DiagonalHalting.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_diagonal_halting_verification.json`: 35 theorems, axiom tally Quot.sound, propext: 1; none: 29; propext: 5. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED, CONDITIONAL where they use the owed premise):

- `pair_halting_no_allowed_decider`
- `self_halting_no_allowed_decider`
- `unit_full_countermodel`
- `row_system_self_countermodel`
- `row_system_pair_countermodel`
- `bool_system_decided_outside_class`
- `no_decider_transport`
- `transport_needs_closure_fixture`
- `transport_needs_iff_fixture`
- `nfReach_no_allowed_decider`
- `nfReach_undecidable_of_fixed_interpreter`
- `loop_rules_nfReach_decided_outside_class`
- `o05_start_closure_needed`
- `o05_sim_needed`

All 35 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`, `fixed_interpreter_in_rewriting_model`.

Named modelling inputs (hypotheses or declared carriers, not Lean axioms):

- S0_lean_core_host
- Realises with closure under negation (self form) or under the flipped diagonal (two-argument form): hypotheses of the headlines
- closure of the allowed word-decider class under precomposition with the start-word map (hypothesis hclos and part of the owed admission; legacy OPEN startWord_computable)
- fixed_interpreter_in_rewriting_model (OWED, plan item O05): Realises, negation closure, simulation iff, start-map closure; contains no undecidability statement

Edges:

- from `OWE-55` (requires_admission): DER-188 names fixed_interpreter_in_rewriting_model, provided by OWE-55.
- from `OWE-01` (requires_admission): DER-188 names S0_lean_core_host, provided by OWE-01.
- from `DER-182` (derives): imports Computation.Rewriting and uses Step, Reach and Irreducible.
- from `DER-108` (derives): imports DiagonalFlip and uses diagFlip and diagFlip_ne_row for the two-argument headline.
- from `DER-17` (extends_to): the interpreter diagonal non-exhaustion of InternalMetatheory has the same diagonal shape; cited, not imported.
- from `DER-187` (extends_to): the rewriting bridge takes a simulation iff of the shape carried by the Turing node as a hypothesis; cited, not imported.
- to `OWE-57` (motivates_bridge, OPEN): Output decoding of the fixed interpreter at the TM0 level: open. halting equivalence alone is carried; the output form is open.
- to `OWE-63` (motivates_bridge, OWED or OPEN): Halting obstruction for computable deciders: the allowed class is the class of computable predicates. the obstruction is relative to the declared class of allowed deciders.

## §4. Legacy Differences and Falsification Boundary

Legacy: Lean 4.35 + Mathlib, class fixed to Computable, system fixed to Nat.Partrec.Code, halting taken at a fixed input n with the code varying (fun c => (eval c n).Dom), diagonal discharged by Mathlib's ComputablePred.halting_problem (uses Classical.choice), TM0 simulation via Mathlib compilers, start words chosen by Classical.choose. Here: core Lean 4.33, abstract program system and allowed classes; the self form is self-application on quote e and the two-argument form ranges over quoted codes; the diagonal content is the explicit premise Realises plus negation or flipped-diagonal closure (each shown needed by a countermodel); the pointwise diagonal is a lemma, disclosed as classically equivalent to the conclusion; the simulation iff is a hypothesis (C05 supplies it for TM0); the legacy computable_closed_under_computable_reduction (closure discharged from computability of the map) is not carried and became the hypothesis hclos; the fixed interpreter is owed as fixed_interpreter_in_rewriting_model. The rewriting bridge is the transport theorem applied to NFReach and uses nothing specific about Reach or Irreducible beyond the simulation iff. Not carried: used_marks_finite, used_state_marks_finite, card_G1, tm2_computes_eval, dom_chain, the Kleene evaluator code, halting_transport_instance (identity reduction exercise). The PLAN clause 'with C05, normal-form reach of the simulating rules is undecidable' is not stated here (C05 is not imported); the composition through C05's halts_iff is left to integration.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_diagonal_halting_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
