---
id: "DER-172"
code: "FINITE-COMPUTATION-IDENTIFICATION-UNDO-CENSUS"
title: "Bounded census: identification undone by one change vs bare criterion, states n<=4, <=3 assertions"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.IdentificationUndo"
lean_file: "fm/lean/WitnessedDifference/IdentificationUndo.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_identification_undo_verification.json"
parents:
  - "DER-146"
  - "OWE-01"
  - "OWE-04"
children: []
rust_checks:
  - "code/rust/checks/checks_g07/src/bin/check_identification_undo_census.rs"
  - "code/rust/checks/checks_g07/tests/test_check_identification_undo_census.rs"
ledger_rows:
  - "N27"
  - "N28"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-172: Bounded census: identification undone by one change vs bare criterion, states n<=4, <=3 assertions

## §1. Statement

**Claim label: COMPUTED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

This node is a FINITE_COMPUTATION node. Its counts are produced by the Python check named below, not by Lean. The Lean theorems bound to it are general statements of the parent module that the counts instantiate at a stated bound. This paper did not run the Python check; the numbers below are the ones recorded in the DAG node.

Object: the two-relation carrier of DER-146 (a term count and a multiset of atoms `q x y`), its
four single changes, and the question "is the identification of `u` and `v` undone by one later
change, up to a bijective renaming of the terms?"

In plain English: on every small state, test the bare criterion of DER-146 against an exhaustive
search.

Recorded counts (bound: at most 4 terms, at most 3 assertions, two relations):

- 8051 states; 86850 instances (a state with an ordered pair of distinct terms).
- Exhaustive search over every single change after the identification, with a search over
  bijective renamings: 31898 undone, 54952 not undone. The bare criterion (`u` or `v` occurs in
  no assertion) gave 0 disagreements.
- Leftover outcomes of the identifications: 0 nothing left, 31898 clearable, 54952 uncleared.
  Every instance fell in exactly one outcome; the same for all 351365 changes (242771, 53642,
  54952).
- Argument order `(u, v)` against `(v, u)`: 0 differences. Exchanging the two relations: 0
  differences in 86850 instances.
- Exact restorations: 9670 instances, all with a bare term.

Cost measure of the search: 1459242 single changes examined (changes, not renamings; 7792395
renamings were tried in the run).

## §2. Derivation

What the counts instantiate (Lean theorems of DER-146's module, general statements):

- "0 disagreements with the bare criterion": `undone_identify_iff_bare`, with its two directions
  `undone_of_bare` and `bare_of_undone`.
- "all exact restorations have a bare term": `exact_undo_gives_bare`.
- "identifications are clearable iff a term is bare, uncleared otherwise":
  `identify_clearable_iff`, `identify_uncleared_iff`.
- "additions leave nothing", "removals are clearable": `addition_nothing_left`,
  `removal_clearable` (the latter for well-formed states).
- "no instance fell in two outcomes": `outcomes_exclusive_nl_cl`, `outcomes_exclusive_cl_un`, which are the two general exclusivity pairs (nothing left against clearable, clearable against uncleared). The third pair, nothing left against uncleared, is covered in Lean only by `addition_nothing_left` and `removal_only_clearable` (the latter is not bound to this node); the general argument for that pair is unformalised (DER-146 §2), and at the census bound it is a finite computation.
- Control, the empty two-term state: `twoEmpty_identify_restored`.

What the census adds that Lean does not carry. "Every instance fell in at least one outcome" is
coverage (totality) at the bound. No Lean theorem states totality; it needs excluded middle on
`Undone` and is OWE-36. The node explains why coverage holds at this bound: the size change of
each move plus the decided undone test. The 0 differences under exchange of the two relations is
a finite observation about identifications; the legacy open item O2 is not settled in general.

Negative cases recorded in the node: the criterion "both terms bare" disagrees on the state with
2 terms and `0 r 0` at the pair `(0, 1)`; a non-renaming restoration is refused.

## §3. Lean Correspondence

Module `WitnessedDifference.IdentificationUndo` in `fm/lean/WitnessedDifference/IdentificationUndo.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_identification_undo_verification.json`: 33 theorems, axiom tally Quot.sound, propext: 25; none: 6; propext: 2. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

This node binds 11 of the 33 theorems of that receipt (the module belongs to another node; see the edges). Every name below was checked against a `theorem` declaration in the source file:

`undone_identify_iff_bare`, `undone_of_bare`, `bare_of_undone`, `exact_undo_gives_bare`, `addition_nothing_left`, `removal_clearable`, `identify_clearable_iff`, `identify_uncleared_iff`, `outcomes_exclusive_nl_cl`, `outcomes_exclusive_cl_un`, `twoEmpty_identify_restored`.

Python checks named by the node (not run by this paper): `scripts/check_identification_undo_census.py`, `tests/test_check_identification_undo_census.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M3_step_history_dynamics`.

Edges:

- from `DER-146` (derives): The finite computation instantiates 11 statements of this module at a stated bound and extends none of them beyond it.
- from `OWE-01` (requires_admission): The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.
- from `OWE-04` (requires_admission): The check is stated on the carrier of the Lean statements it instantiates, which name M3_step_history_dynamics.

## §5. Source Provenance and Differences

Recorded in the node: H3V7N5QF@e38945d (no file path is given in the node for the census source).
The script is `scripts/check_identification_undo_census.py` with its test
`tests/test_check_identification_undo_census.py`; the node's doc reference is
`dag/derivations/integration/legacy_2026-11-09/WAVE4_REPORT.md`.

## §6. Limits and What Is Not Claimed

- A pass does not show larger states, restoration by two or more changes, or O2 in general (node).
- Symmetry in the argument order follows from the symmetric criterion; it is not extra evidence.
- 1459242 is a count of examined changes, a cost of the search, not a minimum.
- The census treats the assertion list as a multiset; the Lean carrier is a list and `Renaming`
  ignores the order, so the two agree on what is tested.
- No Lean theorem states any of the numbers above.

## §7. Discrepancies

None between the node's Lean bindings and the source: the eleven bound names exist in
`fm/lean/WitnessedDifference/IdentificationUndo.lean` with the statements used above.

Carried over from DER-146: the node cites `outcomes_exclusive_nl_cl` and `outcomes_exclusive_cl_un`
for "exactly one outcome". Those two theorems cover two of the three pairs of outcomes; the pair
nothing-left against uncleared has no general Lean theorem (see the DER-146 paper). At the census
bound the "exactly one" count is finite-computation output, and
the remaining general argument for the third pair is unformalised.

The same bookkeeping observation as for the other census nodes: bucket DERIVED, receipt shared
with DER-146 (33 theorems, of which this node binds 11).
