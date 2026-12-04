---
id: "DER-88"
code: "WDP-SEED22-PAIR-EXCESS-EXACT-CHANGE-MINIMUM"
title: "Seed-22 Pair-Level Exact Change Minimum n + Sum |excess| with Parity and Reachability Obstructions"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.PairExcessCost"
lean_file: "fm/lean/WitnessedDifference/PairExcessCost.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_pair_excess_cost_verification.json"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "TFQ-0391"
  - "DER-70"
  - "DER-37"
children:
  - "DER-96"
  - "DER-97"
  - "DER-99"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_pair_excess_cost_mutations.rs"
  - "code/rust/checks/checks_g06/src/bin/check_pair_excess_counts.rs"
  - "code/rust/checks/checks_g06/tests/test_pair_excess_counts.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-88: Seed-22 Pair-Level Exact Change Minimum n + Sum |excess| with Parity and Reachability Obstructions

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification (an exact change count on a declared change system), with three structural obstructions on that system. No physical reading.

**The model.** A state `St` has `n` terms written `0 … n − 1` and a list `A` of atoms `⟨q, x, y⟩` with `q ∈ {r, s}`. The order of the list is not data: every statement about results is made up to `List.Perm`. There are four kinds of change (`Step`): add a term, add an assertion between present terms, remove an asserted atom, identify two different present terms. One pass splits the atom list into a plain part (`plain`, no pair asserted in both relations) and the pairs `x r y`, `x s y` taken out together (`together`). The integer excess is

    excess G x y = (multiplicity of x r y in G) − (multiplicity of x s y in G).

Two states have the same result (`Same G H`) when they have equally many terms and their plain parts are rearrangements of each other. The potential is `phi G = G.n + (plain G.A).length`.

**What is derived.**

1. Sameness is equality of term count and of the excess function, and that is the relation `WdpBatch4.Same22` on excess functions (no second copy of it is made).
2. On a well-formed state, `phi G = n + Σ_{x,y<n} |excess G x y|`.
3. One change raises `phi` by at most one and flips its parity; so no single change returns to the result it started from.
4. **The minimum.** Task: starting from the empty state, reach some state with the same result as a well-formed state `G`. Comparison class: all finite sequences of the four changes (`Reach empty H k`). Cost measure: the number of changes `k`. Value: `phi G`. It is attained by additions only, and every sequence in the class that reaches the result of `G` has `k ≥ phi G`.
5. A sequence of exactly that length is additions only and ends in a state with no pair asserted in both relations.
6. Between well-formed states, `H`'s result is reachable from `G` exactly when `H` has a term or `G` has none. The first change from the empty state can only add a term, and from a state with a term the empty result is never reached again.
7. Two negative fixtures bound the reading of items 3 and 4 (see §2, step 7).

## §2. Derivation

Step 1 (sameness is excess). `same_iff_excess`: `Same G H ↔ G.n = H.n ∧ ∀ x y, excess G x y = excess H x y`. `same_iff_same22` restates the right side as `WdpBatch4.Same22 (excess G) (excess H)`. The supporting list lemmas (`perm_of_count`, `plain_perm_iff`, `count_plain`, `Together.count`) count atoms by hand because the core `List.erase` lemmas reach `Classical.choice`.

Step 2 (the potential as a sum). `phi_eq_excess` (hypothesis `G.WF`): `phi G = G.n + gridSum G.n (fun x y => (excess G x y).natAbs)`. The plain part keeps, for each pair, `|M_r − M_s|` atoms (`cell_plain_eq_natAbs`), and the length of the plain part is the grid sum of those counts (`length_eq_gridSum`).

Step 3 (one change). `Step.phi_le`: `phi H ≤ phi G + 1`. `Step.phi_parity`: `(phi G + phi H) % 2 = 1`. Since `Same` preserves `phi` (`Same.phi`), a change with `Same G H` would give an even sum; `Step.not_same` states `¬ Same G H` for every `Step G H`.

Step 4 (upper bound). `reach_plainSt` (hypothesis `G.WF`): `AddReach empty G.plainSt (phi G)`. The plain state of `G` has the same result as `G` (`same_plainSt`) and is built by `G.n` term additions followed by one addition per plain atom (`addReach_terms`, `addReach_atoms`).

Step 5 (lower bound and the minimum). Along any sequence the potential rises by at most the number of changes (`Reach.phi_le`), and `phi empty = 0` (`phi_empty`). `fewest_changes` (hypothesis `G.WF`) states both halves:

    (∃ H, Same H G ∧ Reach empty H (phi G)) ∧ ∀ H k, Same H G → Reach empty H k → phi G ≤ k.

`shortest_additions`: if `Reach empty H k` and `k = phi H` then `AddReach empty H k ∧ together H.A = []`.

Step 6 (reachability). `reach_criterion` (both states well formed): `ReachR G H ↔ 0 < H.n ∨ G.n = 0`, where `ReachR` is reachability of the result. `first_change_adds_term`: `Step empty H → H = empty.addTerm`. `empty_never_returned`: for well-formed `G` with `0 < G.n`, `¬ ReachR G empty`.

Step 7 (negative fixtures). `two_changes_return`: `Reach oneTerm pairState 2 ∧ Same pairState oneTerm`; adding `0 r 0` then `0 s 0` to the one-term state returns to the start's result, so the no-return statement of step 3 holds for one change and not for two. `fixture_phi_lt_size`: `phi pairState < pairState.size ∧ phi pairState = 1`; on that state the cost of the result (1) is below the plain size `n + #atoms` (3).

## §3. Lean Correspondence

Module `WitnessedDifference.PairExcessCost` in `fm/lean/WitnessedDifference/PairExcessCost.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_pair_excess_cost_verification.json`: the receipt records 94 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 52; none: 16; propext: 26. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 94 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `same_iff_excess`
- `same_iff_same22`
- `phi_eq_excess`
- `Step.phi_le`
- `Step.phi_parity`
- `Step.not_same`
- `reach_plainSt`
- `fewest_changes`
- `shortest_additions`
- `reach_criterion`
- `first_change_adds_term`
- `empty_never_returned`
- `two_changes_return`
- `fixture_phi_lt_size`

Supporting statements bound to the node: `Rel.other_ne`, `Atom.partner_ne`, `Atom.partner_inj`, `Atom.partner_eq_iff`, `count_cons_if`, `count_cons_same`, `count_cons_diff`, `mem_of_count_pos`, `count_pos_of_mem`, `count_eq_zero_of_not_mem`, `eq_nil_of_count_zero`, `del_cons_self`, `del_cons_ne`, `count_del_self`, `count_del_ne`, `mem_of_mem_del`, `length_del`, `perm_cons_del`, `perm_of_count`, `Atom.mapT_partner`, `glue_lt`, `AddStep.step`, `AddReach.reach`, `Reach.trans`, `Reach.single`, `AddReach.trans`, `Step.wf`, `Reach.wf`, `empty_wf`, `Step.size_step`, `Reach.size_le`, `Reach.additions`, `Step.n_pos`, `Reach.n_pos`, `eq_empty_of_wf`, `plain_cons`, `together_cons`, `together_together`, `perm_split`, `Together.count`, `Together.even`, `Together.map`, `count_plain`, `count_plain_le`, `mem_of_mem_plain`, `plain_reduced`, `plain_perm`, `plain_perm_iff`, `plain_append_together`, `plain_eq_self`, `length_split`, `length_plain_le`, `plain_plain`, `plain_map_perm`, `length_plain_map_le`, `plain_parity`, `Same.refl`, `Same.symm`, `Same.trans`, `same_plainSt`, `Same.phi`, `phi_empty`, `phi_le_size`, `size_eq_phi_add_together`, `rowSum_congr`, `rowSum_add`, `rowSum_zero`, `rowSum_single`, `atom_ite`, `cell_cons`, `length_eq_gridSum`, `cell_plain_eq_natAbs`, `length_plain_cons`, `Reach.phi_le`, `phi_parity_size`, `addReach_terms`, `addReach_atoms`, `reach_clear`, `reach_collapse`, `reach_grow`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03), `M1_carrier_multiplicity` (OWE-04), `M3_step_history_dynamics` (OWE-04).

Edges:

- from `OWE-01` (requires_admission): PairExcessCost requires Lean core host S0_lean_core_host.
- from `OWE-03` (requires_admission): PairExcessCost requires additive cost target S5_additive_cost_target (cost = number of changes).
- from `OWE-04` (requires_admission): PairExcessCost requires carrier multiplicity M1 and step history dynamics M3.
- from `TFQ-0391` (derives): PairExcessCost imports WdpBatch4 and bridges its Same to WdpBatch4.Same22 (same_iff_same22).
- from `DER-70` (extends_to): Aggregate potential minimum of AdmissionCount refined to the pair-level minimum n + sum |excess| with identification and removal changes.
- from `DER-37` (extends_to): Seed-25 pair transport along term identifications is extended by the seed-22 cost, which counts an identification as one of the four changes priced by phi.
- to `DER-96` (derives; DERIVED): ObstructionProtocolWitnesses imports PairExcessCost: its St, Step, Reach, Atom.partner, empty, oneTerm and pairState carry the cross-relation guard, with Atom.partner_ne, Atom.partner_eq_iff and mem_of_mem_del in the arguments. Neither its cost statements nor its relation Same are used.
- to `DER-97` (derives; DERIVED): GaugeCostDistance imports the PairExcessCost carrier, Step, Reach, AddReach, plain, excess, phi, gridSum, phi_eq_excess, fewest_changes and reach_plainSt, and states the seed-23 minimum as the least seed-22 cost phi over the well-formed states of a result (cost3_iff).
- to `DER-99` (derives; DERIVED): TwoRelationChangeCost imports the PairExcessCost carrier, Step, Reach, AddReach, size_step, size_le and additions, and states the exact-state minimum equal to size beside its result-level minimum phi.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only rebuild of H3V7N5QF at revision `e38945d`, package `lean4_core/Twentysecond/` (files `Basic.lean`, `State.lean`, `Plain.lean`, `Same.lean`, `Cost.lean`, `Reach.lean`; toolchain 4.33.1 there, rebuilt on Lean 4.33.0 core here). The DAG statement lists `{State,Plain,Same,Cost,Reach}.lean`; the module header also names `Basic.lean`.

Reconstructed: the state, the four changes, the plain/together split, sameness in its fixed-writing plain-part form, the cost and reachability statements above. Not carried (stated in the module header): the source's `Swap`, `Rename`, `Merge`, `Undo`, `Record`, the generated sameness `Gen`, the congruence lemmas, and the source theorem that the generated sameness equals `Same`.

Named modelling inputs (hypotheses or declared carriers, not Lean axioms): reading C-inh of the source (the ninth seed's readings of state, letters and changes are inherited, which fixes `St` and the four constructors of `Step`); the `List.Perm` reading of states (no quotient type is formed); reading C-J1 (sameness taken as the definition `Same`).

## §6. Limits and What Is Not Claimed

- The minimum is for the task "reach the result", not "reach the state itself". For reaching the exact state the minimum is the size (DER-99, `exact_vs_result` there); `fixture_phi_lt_size` is the fixture that separates the two.
- The comparison class is sequences of the four declared changes, with each change costing one. No other change system and no weighted cost is covered. The cost target itself is an admission (`S5_additive_cost_target`).
- `phi_eq_excess`, `reach_plainSt`, `fewest_changes`, `reach_criterion` and `empty_never_returned` carry a well-formedness hypothesis; nothing is stated for states with atoms between absent terms.
- "No return" is a one-change statement. `two_changes_return` shows it fails at two changes.
- Not claimed: that `Same` is the sameness generated by the source's moves (that source theorem is not reconstructed); any statement about entropy, rates or probability; any physical reading of terms, relations or changes.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
