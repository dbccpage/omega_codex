---
id: "DER-165"
code: "FINITE-COMPUTATION-OBSTRUCTION-READINGS-CENSUS"
title: "Bounded census (at most 3 terms): M1/M2 obstruction readings, refuse/perform closures, written vs class"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "3_POST_SEAL_SEPARATION_AND_RETENTION"
lean_module: "WitnessedDifference.ObstructionReadings"
lean_file: "fm/lean/WitnessedDifference/ObstructionReadings.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_obstruction_readings_verification.json"
parents:
  - "DER-95"
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
children: []
rust_checks:
  - "code/rust/checks/checks_g04/src/bin/check_obstruction_readings_census.rs"
  - "code/rust/checks/checks_g04/tests/test_check_obstruction_readings_census.rs"
ledger_rows:
  - "N04"
  - "N12"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-165: Bounded census (at most 3 terms): M1/M2 obstruction readings, refuse/perform closures, written vs class

## §1. Statement

**Claim label: COMPUTED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

This node is a FINITE_COMPUTATION node. Its counts are produced by the Python check named below, not by Lean. The Lean theorems bound to it are general statements of the parent module that the counts instantiate at a stated bound. This paper did not run the Python check; the numbers below are the ones recorded in the DAG node.

Object: the one-relation change system of DER-95 (terms, asserted pairs, optional two names; four
kinds of change; readings M1 and M2 of "obstructed").

In plain English: on every small state, compare the two readings of "obstructed" change by
change, and close the given state under refusing and under performing.

Recorded counts (bound: 1 to 3 terms; closures at 3 terms and 6 or 12 rounds):

- States: 662 loop-free and 4542 with a loop, both name conventions; 129 loop-free classes.
- M1 against M2: 8444 changes on loop-free states, 0 disagreements; 58604 changes on states with
  a loop, 40717 disagreements, none with M1 true and M2 false.
- Closures of the given state under A-replace and A-perform (3 terms, 6 rounds, four runs): 201
  results (20, 85, 20, 76) and 1188 results (105, 486, 111, 486); no A-replace result has a loop;
  the two loop beginnings are reached only under A-perform; 874 term-bound exits and 400
  round-bound unexpanded results; the one-term state is at depth 2 in both.
- Class depth equals least written depth (0 disagreements; the node notes the second computation
  shares helper functions).
- Written closure (3 terms, 12 rounds): names kept 137 writings, 109 classes (28 split); names
  forgotten 69 writings, 20 classes (15 split); orbit size times stabiliser size equals `n!` on
  all 206 reached writings.

Cost measure of the enumeration: (state, change) pairs examined in the first census and the
closures, 100151. Canonical-form, orbit and verification work is not counted, so this is not a
running-time bound.

## §2. Derivation

What the counts instantiate (Lean theorems of DER-95's module, general statements):

- "M1 true and M2 false never occurs": `m1_imp_m2`.
- "0 disagreements on loop-free states": `m1_iff_m2_of_loopFree`.
- "disagreements exist on states with a loop": `loopy_disagree` (one decided witness).
- The loop-free / has-a-loop split of the states: `hasXrx_iff_not_loopFree`.
- "no A-replace result has a loop": `Reach17.loopFree` and `no_xrx_unobstructed`.
- "the loop beginnings are reached only under A-perform": `refusal_does_not_enter` (adding `0 r 0`)
  and `perform_first_givenA` (identifying 0 and 1, with `oneTerm` at two changes both ways).
- The identified given state is `oneLoop`: `identify_given_eq`.

Direction of support. The Lean theorems hold for all states; the census agrees with them at the
bound and adds numbers the theorems do not give (how many states, how many disagreements, the
closure sizes, the writing/class split). The census does not strengthen any theorem.

Negative cases recorded in the node: a wrong reading is refused by the census comparison; a
corrupted depth table is refused.

## §3. Lean Correspondence

Module `WitnessedDifference.ObstructionReadings` in `fm/lean/WitnessedDifference/ObstructionReadings.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_obstruction_readings_verification.json`: 83 theorems, axiom tally Quot.sound, propext: 73; none: 6; propext: 4. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

This node binds 9 of the 83 theorems of that receipt (the module belongs to another node; see the edges). Every name below was checked against a `theorem` declaration in the source file:

`hasXrx_iff_not_loopFree`, `m1_imp_m2`, `m1_iff_m2_of_loopFree`, `loopy_disagree`, `Reach17.loopFree`, `no_xrx_unobstructed`, `refusal_does_not_enter`, `perform_first_givenA`, `identify_given_eq`.

Python checks named by the node (not run by this paper): `scripts/check_obstruction_readings_census.py`, `tests/test_check_obstruction_readings_census.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `S5_additive_cost_target`, `M3_step_history_dynamics`.

Edges:

- from `DER-95` (derives): The finite computation instantiates 9 statements of this module at a stated bound and extends none of them beyond it.
- from `OWE-01` (requires_admission): The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.
- from `OWE-03` (requires_admission): The check is stated on the carrier of the Lean statements it instantiates, which name S5_additive_cost_target.
- from `OWE-04` (requires_admission): The check is stated on the carrier of the Lean statements it instantiates, which name M3_step_history_dynamics.

## §5. Source Provenance and Differences

Recorded in the node: H3V7N5QF@e38945d (no file path is given in the node for the census source).
The node says the census counts are new. The script is `scripts/check_obstruction_readings_census.py`
with its test `tests/test_check_obstruction_readings_census.py`; the node's doc reference is
`dag/derivations/integration/legacy_2026-11-09/WAVE4_REPORT.md`.

## §6. Limits and What Is Not Claimed

- A pass shows nothing beyond 3 terms and 6 or 12 rounds (node).
- The census does not recompute the legacy base cost formula, `remove_first_differs` or
  `refusal_changes_something` (node).
- The equality "class depth = least written depth" was checked by a second computation that shares
  helper functions with the first; it is not an independent check.
- 100151 is a count of examined pairs, a cost of the enumeration. It is not a lower bound, not a
  minimum and not a running time.
- The closure counts depend on the chosen bounds (the 874 term-bound exits and 400 round-bound
  unexpanded results are states the closure did not expand).
- No Lean theorem states any of the numbers above.

## §7. Discrepancies

None between the node's Lean bindings and the source: the nine bound names exist in
`fm/lean/WitnessedDifference/ObstructionReadings.lean` with the statements used above.

One bookkeeping observation, not a contradiction: the node's bucket is DERIVED with status detail
LEAN4_AND_PYTHON_VERIFIED, and its receipt is the parent module's receipt (83 theorems, of which
this node binds 9). The numbers in the node's statement are Python output; no Lean declaration
states them.
