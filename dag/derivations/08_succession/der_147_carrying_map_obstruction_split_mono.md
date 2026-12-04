---
id: "DER-147"
code: "H3V-CARRYING-MAP-OBSTRUCTION-SPLIT-MONO"
title: "Carrying Maps Along Changes Without Removal, Persisting Obstructions, and the Split Number"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "1_MINIMAL_CHAIN_CORE"
lean_module: "WitnessedDifference.CarryingMapObstruction"
lean_file: "fm/lean/WitnessedDifference/CarryingMapObstruction.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_carrying_map_obstruction_verification.json"
parents:
  - "DER-87"
  - "TFQ-0537"
  - "DER-02"
  - "OWE-01"
  - "OWE-04"
children:
  - "OWE-38"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_carrying_map_obstruction_mutations.rs"
ledger_rows:
  - "N04"
  - "N08"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-147: Carrying Maps Along Changes Without Removal, Persisting Obstructions, and the Split Number

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction.

Carrier: states with listed terms, listed asserted pairs and two names. The change system here
has no removal: `Step3` is identify two terms, add a term, or add an assertion, and `Reach` is its
reflexive-transitive closure.

A carrying map `Carries q s t` is a function `q` on terms that sends terms of `s` to terms of
`t`, asserted pairs to asserted pairs, and names to names.

In plain English: without removal, everything asserted is carried forward, so an obstruction
once present stays present.

1. Every change and every sequence has a carrying map.
2. A loop `x r x` is never cleared; legality (no loop) holds at the start iff it holds at the end.
3. An asserted pair keeps its images related, and identifying the images stays obstructed.
4. No change is a removal; from a state asserting `a r b`, the outcome "remove `a r b`, then
   identify `a` and `b`" is unreachable.
5. Split number. `Split s k`: some colouring `c : Nat -> Fin k` puts no asserted pair of `s`
   inside one class. A `k`-split of the later state pulls back to a `k`-split of the earlier one,
   so least split numbers do not decrease along a sequence.
   Task: split the terms into classes with no asserted pair inside a class. Comparison class:
   colourings `c : Nat -> Fin k` of all of `Nat`. Cost measure: `k`.

## §2. Derivation

Carrying maps. `Carries.id`, `Carries.comp`. `mem_identify_iff` describes the assertions of an
identified state as the image under `merge u v`. `Step3.carries` (the map is `merge u v` for an
identification and the identity for the two additions) and `Reach.carries` (composition).

Loops and legality. `no_return_to_legal`: if `s` asserts some `x r x` and `Reach s t` then `t` is
not legal (the loop is carried to a loop). `Step3.legal` gives the forward direction and
`Reach.legal_iff : s.Legal <-> t.Legal`.

Persistence. `obstruction_persists`: for `(u, v)` asserted in `s`, there is a carrying `q` with
`(q u, q v)` asserted in `t`. `identify_images_obstructed`: identifying `q u` and `q v` in `t`
would create a loop, by `identification_obstructed_iff` of DER-87.

No removal. `Step3.ne_remove`. `names_stay_apart`: if `a != b` and `a r b` is asserted, the names
stay on different terms. `removal_answer_unreachable`.

Split number. `Carries.split`: compose the colouring with `q`. `split_mono`, `least_split_mono :
LeastSplit s k -> LeastSplit t k' -> k <= k'`. `split_zero_false`.

Fixtures. `step_path_tri` (the path on three terms becomes the triangle by one added assertion);
`fixture_split_rises` (`Split path 2`, not `Split tri 2`, `Split tri 3`); `least_split_path`
(2), `least_split_tri` (3), `fixture_least_split`. Negative fixtures:
`fixture_removal_lowers_split` (a removal takes the triangle back to the path, so monotonicity
needs the no-removal class); `fixture_removal_reachable_without_pair` (without `a r b` asserted
the removal outcome is reached). `fixture_instance` shows the hypotheses are satisfiable.

## §3. Lean Correspondence

Module `WitnessedDifference.CarryingMapObstruction` in `fm/lean/WitnessedDifference/CarryingMapObstruction.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_carrying_map_obstruction_verification.json`: 25 theorems, axiom tally Quot.sound, propext: 21; none: 4. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 25 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`Carries.id`, `Carries.comp`, `mem_identify_iff`, `Step3.carries`, `Reach.carries`, `no_return_to_legal`, `Step3.legal`, `Reach.legal_iff`, `obstruction_persists`, `identify_images_obstructed`, `Step3.ne_remove`, `names_stay_apart`, `removal_answer_unreachable`, `Carries.split`, `split_mono`, `least_split_mono`, `split_zero_false`, `step_path_tri`, `fixture_split_rises`, `fixture_removal_lowers_split`, `least_split_path`, `least_split_tri`, `fixture_least_split`, `fixture_instance`, `fixture_removal_reachable_without_pair`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_carrying_map_obstruction_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M3_step_history_dynamics`.

Edges:

- from `DER-87` (derives): Imports IdentificationObstruction: Legal, Image, merge, identification_obstructed_iff, identification_legal_iff.
- from `TFQ-0537` (extends_to): Sits beside pointed relation independence without importing it; adds persistence of obstructions along changes.
- from `DER-02` (extends_to): Sits beside the closure and merger algebra without importing it; adds the change system without removal.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-04` (requires_admission): The module works over step histories (runs of changes) of the declared change system.
- to `OWE-38` (motivates_bridge): The split number is carried through its monotonicity and fixtures and its clique-size lower bound is listed as open.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of H3V7N5QF@e38945d `lean4/Second/Carry.lean`,
`Step.lean`, `Answers.lean`.

Differences recorded in the node: lists instead of finite sets; extensional removal; no step
count.

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: term and assertion lists as carrier;
  `DecidableEq Nat` inside `merge`; colouring of all of `Nat` (only endpoints of asserted pairs
  are tested).
- The split statements are monotonicity plus two computed least values (path 2, triangle 3). No
  lower bound in terms of cliques and no matching upper bound is stated; the clique bound is
  OWE-38.
- `names_apart` and `two_terms` of the source are not carried.
- Everything here is for the system without removal. With removal the conclusions fail
  (`fixture_removal_lowers_split`).
- The split number is not called a chromatic number in the Lean and no graph-theoretic import is
  made.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
