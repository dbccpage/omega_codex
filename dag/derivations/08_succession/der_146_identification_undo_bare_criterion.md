---
id: "DER-146"
code: "H3V-IDENTIFICATION-UNDO-BARE-CRITERION"
title: "Identification Is Undone by One Change Up to Renaming Exactly When a Term Is Bare"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.IdentificationUndo"
lean_file: "fm/lean/WitnessedDifference/IdentificationUndo.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_identification_undo_verification.json"
parents:
  - "DER-99"
  - "DER-02"
  - "DER-18"
  - "OWE-01"
  - "OWE-04"
children:
  - "DER-172"
  - "OWE-36"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_identification_undo_mutations.rs"
ledger_rows:
  - "N27"
  - "N28"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-146: Identification Is Undone by One Change Up to Renaming Exactly When a Term Is Bare

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction, on the `PairExcessCost` carrier (a term count `n` and a list of atoms
`q x y` over two relations), with its four changes `Step` (add a term, add an assertion, remove
an assertion, identify two terms).

Definitions. `Renaming G K`: `K` is `G` up to a bijection of the terms `0 .. n-1` (supplied with
its inverse) and the order of the assertions. `Undone G H`: some `K` with `Step H K` is a renaming
of `G`. `Bare G u`: `u` occurs in no assertion of either relation.

Criterion, in plain English: merging two different terms can be taken back by one later change
(up to renaming) exactly when one of the two terms had nothing asserted about it.

    undone_identify_iff_bare :
      u < G.n -> v < G.n -> u != v ->
      (Undone G (G.identify u v) <-> Bare G u or Bare G v).

Leftover classification (chosen reading C-L1: "cleared" means cleared by one later change). For a
change `G -> H`: nothing left (`H.size = G.size + 1`), clearable (`H.size + 1 = G.size` and
`Undone G H`), uncleared (`H.size + 1 = G.size` and not `Undone G H`). An addition leaves nothing;
removal of an asserted atom of a well-formed state is clearable; an identification of distinct
terms is clearable iff a term is bare and uncleared otherwise.

## §2. Derivation

Renaming tools. `swp_swp`, `swp_lt`, `Renaming.refl`, `iso_swp`, `iso_backU`.

Bare implies undone (`undone_of_bare_left`, `undone_of_bare_right`, `undone_of_bare`). The
identification glues `v` into `u` and closes the gap. The undoing change is adding a term; the
renaming is one or two transpositions that move the fresh term to the place of the bare one
(`glue_same`, `backU_glue`, `backV_glue`, `map_glue_back`). Because the bare term has no
assertion, no assertion needs to be moved back onto it.

Undone implies bare (`bare_of_undone`). (i) Only adding a term raises the term count, so the
undoing change is that addition: `undoing_step_is_addTerm`. (ii) `ndist l` counts the distinct
entries of a list; it is invariant under reordering (`ndist_perm`), not raised by a map
(`ndist_map_le`), and strictly lowered by a map that identifies two different entries both
present (`ndist_map_lt`). (iii) `ends` lists the endpoints of the assertions (`ends_map`,
`ends_perm`), and `bare_iff_not_mem_ends`. If neither `u` nor `v` were bare, both are endpoints,
the identification sends them to one term, the distinct-endpoint count falls strictly, and adding
a term plus renaming cannot restore it. The proof needs `u < G.n` and `u != v`, not `v < G.n`.

`undone_identify_iff_bare` joins the two directions. `exact_undo_gives_bare`: if one change
restores `G` exactly (`Step (G.identify u v) G`), a term is bare.

Classification. `addition_nothing_left` (and neither other outcome holds, by size);
`removal_clearable` (re-add the atom; uses `G.WF`); `removal_only_clearable`;
`identify_clearable_iff`, `identify_uncleared_iff`. Exclusivity: two general exclusivity pairs are
named in Lean, nothing left against clearable (`outcomes_exclusive_nl_cl`) and clearable against
uncleared (`outcomes_exclusive_cl_un`). The third pair, nothing left against uncleared, is covered
only after an addition (`addition_nothing_left`) and after a removal of an asserted atom from a
well-formed state (`removal_only_clearable`). The remaining general argument for that pair (the
size equations `H.size = G.size + 1` and `H.size + 1 = G.size` cannot both hold) is unformalised:
it is an argument of this paper, not a declared Lean theorem.

Fixtures. `twoEmpty_identify_restored`: the empty two-term state is restored exactly by adding a
term. `twoBetween_not_undone`: two terms with the single assertion `0 r 1` are not undone, exactly
or up to renaming. Negative fixtures: `removal_needs_wf` (an atom between absent terms: the
removal is not cleared); `identify_same_needs_distinct` (for `u = v` the left side holds and the
right side fails, so `u != v` is needed).

## §3. Lean Correspondence

Module `WitnessedDifference.IdentificationUndo` in `fm/lean/WitnessedDifference/IdentificationUndo.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_identification_undo_verification.json`: 33 theorems, axiom tally Quot.sound, propext: 25; none: 6; propext: 2. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 33 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`swp_swp`, `swp_lt`, `Renaming.refl`, `ndist_perm`, `ndist_map_le`, `ndist_map_lt`, `ends_map`, `ends_perm`, `bare_iff_not_mem_ends`, `glue_same`, `backU_glue`, `backV_glue`, `iso_swp`, `iso_backU`, `map_glue_back`, `undone_of_bare_left`, `undone_of_bare_right`, `undone_of_bare`, `undoing_step_is_addTerm`, `bare_of_undone`, `undone_identify_iff_bare`, `exact_undo_gives_bare`, `addition_nothing_left`, `removal_clearable`, `outcomes_exclusive_nl_cl`, `outcomes_exclusive_cl_un`, `removal_only_clearable`, `removal_needs_wf`, `identify_clearable_iff`, `identify_uncleared_iff`, `identify_same_needs_distinct`, `twoEmpty_identify_restored`, `twoBetween_not_undone`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_identification_undo_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M3_step_history_dynamics`.

Edges:

- from `DER-99` (derives): Imports TwoRelationChangeCost: addStep_size, and through it the state, the four changes and the identification of PairExcessCost.
- from `DER-02` (extends_to): Sits beside the merger algebra on two positions without importing it; adds the one-change restoration criterion for merging terms.
- from `DER-18` (extends_to): Sits beside the strict no-return law without importing it; adds exactly when an identification is returned from in one change.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-04` (requires_admission): The four changes of PairExcessCost.Step and one-change restoration are the step dynamics.
- to `DER-172` (derives): The finite computation instantiates 11 statements of this module at a stated bound and extends none of them beyond it.
- to `OWE-36` (motivates_bridge): The three outcomes are carried as a relation with exclusivity and the totality of the classification is not stated.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of H3V7N5QF@e38945d `lean4/Tenth/{Step,State}.lean`,
`paper/tenth` D8, `lean4/Twelfth/Step.lean`. The node records that this discharges the tenth
seed's obligation O1 (the Lean statement of D8, both directions).

Differences recorded in the node: lists instead of multiplicity functions; the classification is
a relation, not a function; the criterion is stated without well-formedness; the reverse
direction goes by a count of distinct terms instead of the source's bare-count invariant.

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: reading C-L1 (cleared means one later
  change); renaming by a bijection of the terms with a supplied inverse.
- Totality of the three-outcome classification is not stated: it needs `Undone` or its negation,
  that is, excluded middle on `Undone`. That is OWE-36.
- Restoration by two or more later changes is not treated.
- The legacy open item O2 is not settled. IMG-09 appears only in the module text.
- No minimum is claimed.

## §7. Discrepancies

One minor mismatch between the DAG statement and the Lean source; the corrected wording is used in §2.

The DAG statement says "the three outcomes are pairwise exclusive (outcomes_exclusive_nl_cl,
outcomes_exclusive_cl_un, removal_only_clearable)". The module has general exclusivity theorems
for two of the three pairs: nothing-left against clearable (`outcomes_exclusive_nl_cl`) and
clearable against uncleared (`outcomes_exclusive_cl_un`). For the third pair, nothing-left
against uncleared, there is no general theorem among the 33 declarations; it is covered only in
the two special cases `addition_nothing_left` (after an addition) and `removal_only_clearable`
(after a removal from a well-formed state). The general statement would follow from the
definition of `Leftover.holds` by the same size argument (`H.size = G.size + 1` against
`H.size + 1 = G.size`), but it is not a declared theorem; this paper labels that general argument unformalised. The Lean was not changed; the DAG wording is to be corrected to name two general exclusivity pairs and the two special cases.
