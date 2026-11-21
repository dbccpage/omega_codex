---
id: "DER-167"
code: "FINITE-COMPUTATION-SHARP-OBSERVER-KNOWLEDGE-AND-WINDOW-CAPACITY-CENSUS"
title: "Bounded census: sharp observers, family knowledge on 3-4 points, window-distinct colourings for k<=4, d<=2"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.FamilyKnowledge"
lean_file: "lean4/WitnessedDifference/FamilyKnowledge.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_family_knowledge_verification.json"
parents:
  - "DER-101"
  - "DER-100"
  - "OWE-01"
children:
rust_checks:
  - "code/rust/checks/checks_g05/src/bin/check_sharp_observer_census.rs"
  - "code/rust/checks/checks_g05/tests/test_check_sharp_observer_census.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-167: Bounded census: sharp observers, family knowledge on 3-4 points, window-distinct colourings for k<=4, d<=2

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: finite computation (label `FINITE_COMPUTATION` in the script output). It is evidence at the tested sizes only. It instantiates ten Lean statements of DER-101 and two of DER-100, and extends none of them.

**Classification of the results.** Every count, table and length reported in Parts 1 to 3 is a finite computation at the stated sizes; none is the conclusion of a Lean theorem. The ten theorem links of this node are shared with DER-101 and state general facts about `Knows` and `information`; they do not carry the census tables. Part 1 has no Lean counterpart. Part 3 uses DER-100 results (`colour_window_collision`, the fixture `radius_one_separates_below_threshold`) declared in `lean4/LocalStrategyCapacity.lean`, outside this node's listed module `lean4/WitnessedDifference/FamilyKnowledge.lean`.

**Part 1, sharp observers.** Carrier: the points `0 … n − 1` with `n = 3` or `4`. An actor is a table from the carrier to `range(n)` (all 27 and 256 of them). A view is a subset of the carrier; an observer is a tuple of `m` views (`m = 1` on 3 points, `m = 2` on 3 and 4 points). The observer separates two points when some view holds exactly one of them. It is sharp for an actor when it separates exactly the pairs the actor separates; sufficient when the points it merges are merged by the actor; consistent when the points it separates are separated by the actor; absolute when it is adequate for every table.

- Resolution census: an actor has a sharp `m`-view observer exactly when it has at most `2^m` fibres. 0 disagreements on 27, 256 and 256 tables; the bit observer of the fibre index is sharp in 21, 88 and 256 cases.
- Absolute observers: adequacy over every table against "all distinct pairs separated": 0 violations; 0 of 8 one-view observers on 3 points and 24 of 256 two-view observers on 4 points are absolute.
- Sharp iff sufficient and consistent: 0 violations in 216, 1728 and 65536 observer-by-actor cases (sufficient and not sharp: 18, 612, 11664; consistent and not sufficient: 84, 312, 11664).
- Actors sharply observed by one observer share a partition: 0 violations (2196 and 108928 ordered pairs counted with the diagonal).

**Part 2, knowledge.** Over the 11 families of at most 2 questions from a pool of 4, on 4 points (44 family-question cases, 24 known) and on 3 points (44 cases, 29 known), and over all 27 tables as questions on 3 points (297 cases, 123 known): knowledge against witness-of-ignorance and information stationarity, member knowledge, monotonicity (55, 66 and 243 known-case pairs), closure under composition, and inertness of adjoining a known question. 0 violations.

**Part 3, window capacity.** For each of the 12 pairs `(k, d)` with `k ≤ 4`, `d ≤ 2`, a list of `k^(2d+1) + 2d + 1` positions (lengths 2, 4, 6, 3, 11, 37, 4, 30, 248, 5, 67, 1029) whose interior radius-`d` windows are pairwise distinct, checked by independent slicing, 1410 windows in all. One more position, and a colouring with one repeated window, are refused. At `n = k^(2d+1) + 2d + 2`, exhaustive search over 8454 colourings for `(1,0), (1,1), (1,2), (2,0), (3,0), (4,0), (2,1)` finds none with distinct windows.

**Bounds stated.** Part 3 concerns the window capacity bound of DER-100. Task: pairwise distinct radius-`d` colour windows at the deep positions. Comparison class: colourings with `k` colours of a linear arrangement. Cost measure: alphabet size `k` at fixed radius `d`. The computation exhibits a colouring one below the threshold at the 12 tested pairs and finds none at the threshold at the 7 pairs searched exhaustively. It does not establish the threshold as exact for any other `(k, d)`.

Script cost, as reported: 208646 observer-by-actor, family-by-question and colouring cases examined. This is a count of cases, not a bound on work.

## §2. The Computation and the Lean Statements It Instantiates

**The script.** `scripts/check_sharp_observer_census.py` enumerates the three parts. The Part 3 colourings are built from a cyclic de Bruijn sequence (Lyndon-word concatenation, written in the script) and checked by a separate function that slices every interior window.

**Run for this paper.** The script was run once from the clone with the repository's Python environment (standard library only). It ended with `PASS`, `"ok": true`, `"mismatches": []`, `"cost": 208646`, `capacity_lengths` equal to the twelve lengths above, `capacity_windows_total: 1410`, `forced_colourings_total: 8454`, `forced_window_distinct_total: 0`, and every `*_violations` count equal to 0. The test file `tests/test_check_sharp_observer_census.py` was not run for this paper.

**Which Lean statements are instantiated (Part 2, module of DER-101).**

- `knows_member`: a member of the family is known by it.
- `knows_mono`: a larger family knows what a smaller one knows.
- `knows_comp`: if `Q` knows `q` then `Q` knows `g ∘ q`.
- `not_knows_iff_witness`: `¬ Knows D Q q ↔ ∃ x y ∈ D, SigEq Q x y ∧ q x ≠ q y`.
- `knows_iff_information_eq`, `information_append_of_knows`, `information_lt_of_not_knows`: adjoining `q` keeps the information iff `Q` knows `q`, and otherwise strictly raises it.
- `information_mono`: a larger family has at least as much information.
- `information_le_carrier`: `information D Q ≤ D.length`.
- `aggregates_inert_knows`: adjoining known members does not change what is known.

**From DER-100 (Part 3).** `colour_window_collision` (two deep indices share a window once `k^(2d+1) + 2d + 2 ≤ n`) with the fixture `radius_one_separates_below_threshold`. These two names are in the module of DER-100 and are not in this node's `lean_theorems` list. `capacity_bound` adds a window-local view, which the census does not have.

**Length convention.** A length in Part 3 counts list positions and equals the chain length `n` of the Lean statements, whose carrier `{0, …, n}` has one further point that no deep window reads.

**No Lean counterpart for Part 1.** The DAG records that no merged Lean module was found, by the searches recorded at integration, for the view-list sharp and absolute observers. Part 1 is computation only.

## §3. Lean Correspondence

Module `WitnessedDifference.FamilyKnowledge` in `lean4/WitnessedDifference/FamilyKnowledge.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_family_knowledge_verification.json`: the receipt records 60 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 34; none: 16; propext: 10. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

This node is a finite computation. It cites 10 of the 60 theorems of that receipt, which are also bound to DER-101 (the node that owns the module). The computation instantiates them at the stated bound and extends none of them. These links do not carry the census tables: the numbers of §1 are outputs of the computation, and no listed theorem states them. The Part 3 statements of DER-100 are in `lean4/LocalStrategyCapacity.lean`, not in this module, and Part 1 has no Lean counterpart.

Lean statements cited (names checked against the Lean source):

- `knows_member`
- `knows_mono`
- `knows_comp`
- `not_knows_iff_witness`
- `knows_iff_information_eq`
- `information_append_of_knows`
- `information_lt_of_not_knows`
- `information_mono`
- `information_le_carrier`
- `aggregates_inert_knows`

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `DER-101` (derives): The finite computation instantiates 10 statements of this module at a stated bound and extends none of them beyond it.
- from `DER-100` (derives): The finite computation instantiates 2 statements of this module at a stated bound and extends none of them beyond it.
- from `OWE-01` (requires_admission): The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.

## §5. Source Provenance and Differences from the Source

Recorded in the node: `research/two_theorems/model.py` and `research/two_theorems/CLAIMS.md` at 19L57G1 revision `217130a`. The script header gives the full revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, names the source functions (`resolution_check`, `absolute_checks`, `sufficiency_checks`, `sharp_fixes_partition_check`, `knowledge_checks`, `tight`, `forced_collision_exhaustive`) and the claim cells (TT-05, TT-06, TT-07c, TT-08 to TT-13, TT-15c, TT-42c, TT-44c), and states that the code is written anew from what those files check, with the source model run read-only only to obtain reference numbers.

## §6. Limits and What Is Not Claimed

- A pass does not show any statement for other carriers, view counts, pools or `(k, d)`.
- The general exactness of `k^(2d+1) + 2d + 2` is not claimed; the matching construction for every `k` and `d` is owed (OWE-43).
- Part 1 has no Lean statement behind it. Its counts are observations on 3 and 4 points.
- The knowledge counts are class counts, not bits or entropy.

## §7. Discrepancies between the DAG Text and the Lean

One classification point. The node's `status_detail` is `LEAN4_AND_PYTHON_VERIFIED` and its `lean_theorems` list has ten names, all of which are also bound to DER-101. The node's own content is a Python computation (the statement begins `FINITE_COMPUTATION`); Part 1 has no Lean counterpart, and the two DER-100 statements that Part 3 instantiates are named in the statement text but are not in this node's `lean_theorems` list (they are declared in `lean4/LocalStrategyCapacity.lean`, not in this node's `lean_file`). The ten listed names are declared in the Lean file with the statements summarised in §2. No disagreement was found between the DAG numbers and the script output of the run above.
