---
id: "DER-99"
code: "H3V-TWO-RELATION-CHANGE-COST-EQUALS-SIZE"
title: "Two-Relation Exact Change Minimum Equals Size, Parity Alternation, Cost Additivity over Parts and Part-Decided Reachability"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.TwoRelationChangeCost"
lean_file: "fm/lean/WitnessedDifference/TwoRelationChangeCost.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_two_relation_change_cost_verification.json"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-88"
  - "DER-70"
children:
  - "DER-144"
  - "DER-146"
  - "OWE-42"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_two_relation_change_cost_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-99: Two-Relation Exact Change Minimum Equals Size, Parity Alternation, Cost Additivity over Parts and Part-Decided Reachability

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification. The module states an exact change count on a finite change system. It is not a formal distinction between objects, not a structural obstruction and not a performed witnessing.

**The model.** The carrier is the state `St` of DER-88 (`n` terms, a list of atoms `⟨q, x, y⟩`, `q ∈ {r, s}`) with its four changes. Two choices differ from DER-88. First, the list order is data: a state is reached only when exactly that list is reached. Second, identification is read as a sum: `St.identify` maps every atom and keeps all of them, so merged multiplicities add and nothing cancels. The size of a state is `n + #atoms`. Every minimum has the shape `IsMin P m`: `P m` holds and `m ≤ k` whenever `P k`.

**What is derived.**

1. A sequence of additions raises the size by its length, and a sequence of changes is additions only exactly when it does. Every change flips the parity of the size.
2. **The minimum.** Task: reach the well-formed state `g` itself (same term count, same list of assertions) from the empty state. Comparison class: every finite sequence `Reach empty g k` of the four changes. Cost measure: the number of changes `k`. Value: `g.size`, attained by additions only; every sequence of that length is additions only.
3. The states reachable from the empty state are exactly the well-formed ones.
4. **Single-relation part.** Task: reach the `q`-part of `g` (its terms and its atoms of relation `q`) from the empty state. Comparison class: sequences whose added atoms are all of relation `q` (`ReachOn (isOn q)`); the same value holds over the unrestricted class `Reach`. Cost measure: number of changes. Value: the size of the part.
5. **Additivity.** The minimum for `g` equals the minimum for its `q`-part plus the number of atoms of the other relation. The two single-relation minima add up to the two-relation minimum plus the number of terms, so they are not its sum unless `n = 0`.
6. Reaching `H` itself from `G` (both well formed, every atom of `H` allowed by the restriction) is possible exactly when `H` has a term or `G` has none; the same holds for the `q`-parts, so the other relation imposes nothing on reachability.
7. Six negative fixtures (§2, step 6).

## §2. Derivation

Step 1 (size and parity). `addReach_size`: `AddReach G H k → H.size = G.size + k`. `addReach_iff_size`: for `Reach G H k`, `AddReach G H k ↔ H.size = G.size + k`; the reverse direction is `Reach.additions` of DER-88. `step_parity`: `(G.size + H.size) % 2 = 1` for one change. `reach_parity`: `(G.size + H.size + k) % 2 = 0` for a sequence of length `k`. No well-formedness hypothesis is used for parity.

Step 2 (the minimum). `fewest_changes_size` (hypothesis `g.WF`): `IsMin (Reach empty g) g.size`. The lower bound `size_le_length` is `Reach.size_le` of DER-88 at the start `empty`; the upper bound `addReach_state` assembles term additions and atom additions that reach `g` itself. `shortest_attained_by_additions`: `AddReach empty g g.size ∧ IsMin (Reach empty g) g.size`. `shortest_are_additions`: `Reach empty g k` with `k = g.size` gives `AddReach empty g k`.

Step 3 (which states are results). `result_iff`: `(∃ k, Reach empty g k) ↔ g.WF`.

Step 4 (parts). `part_fewest_changes` (hypothesis `g.WF`): `IsMin (ReachOn (isOn q) empty (part q g)) (part q g).size`. `part_minimum_same_with_and_without_restriction` adds `IsMin (Reach empty (part q g)) (part q g).size`: restricting added atoms to relation `q` does not change the minimum.

Step 5 (additivity). `cost_adds_up`: there are `a`, `c` with `IsMin (ReachOn (isOn q) empty (part q g)) a`, `IsMin (Reach empty g) c` and `c = a + total q.other g`. `cost_not_sum_of_parts`: there are `a`, `b`, `c`, the minima for the `r`-part, the `s`-part and `g`, with `a + b = c + g.n`. The arithmetic is the size identity `size_split`; the statements are about minima of sequences, and minima are unique (`isMin_unique`).

Step 6 (reachability and fixtures). `reach_exact_iff` (hypotheses `G.WF`, `H.WF`, `hp : ∀ a ∈ H.A, p a`): `(∃ k, ReachOn p G H k) ↔ 0 < H.n ∨ G.n = 0`. `reach_decided_by_part`: `(∃ k, Reach G H k) ↔ ∃ k, ReachOn (isOn q) (part q G) (part q H) k`. Fixtures:

- `nonwf_not_a_result`: `badState` is not well formed and is not reached from `empty`.
- `one_term_costs_not_sum`: on the one-term state each part costs 1, the state costs 1, and no triple of minima satisfies `a + b = c`.
- `non_shortest_uses_removal`: some sequence reaches the one-term state with length different from its size and is not additions only.
- `exact_vs_result`: `pairState` costs 3 to reach itself (`IsMin (Reach empty pairState) 3`) and 1 to reach its result in the sense of DER-88. The task changes the minimum.
- `restricted_step_class_is_smaller`: adding `0 s 0` is a `Step` and not a `StepOn (isOn .r)`; the restricted class is a proper subclass with the same minimum.
- `reach_exact_needs_hp`: with `p = isOn .r`, `G = empty` and a one-term `H` carrying `0 s 0`, the right side of `reach_exact_iff` holds and `H` is not reached. The hypothesis `hp` is needed.

## §3. Lean Correspondence

Module `WitnessedDifference.TwoRelationChangeCost` in `fm/lean/WitnessedDifference/TwoRelationChangeCost.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_two_relation_change_cost_verification.json`: the receipt records 39 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 26; none: 9; propext: 4. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 39 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `addReach_size`
- `addReach_iff_size`
- `step_parity`
- `reach_parity`
- `fewest_changes_size`
- `shortest_attained_by_additions`
- `shortest_are_additions`
- `result_iff`
- `part_fewest_changes`
- `part_minimum_same_with_and_without_restriction`
- `cost_adds_up`
- `cost_not_sum_of_parts`
- `reach_exact_iff`
- `reach_decided_by_part`
- `nonwf_not_a_result`
- `one_term_costs_not_sum`
- `non_shortest_uses_removal`
- `exact_vs_result`
- `restricted_step_class_is_smaller`
- `reach_exact_needs_hp`

Supporting statements bound to the node: `addStep_size`, `isMin_unique`, `addReach_state`, `size_le_length`, `StepOn.step`, `ReachOn.reach`, `ReachOn.trans`, `ReachOn.single`, `part_wf`, `part_isOn`, `total_rs`, `size_split`, `size_parts`, `reachOn_terms`, `reachOn_atoms`, `reachOn_clear`, `reachOn_collapse`, `reachOn_grow`, `reachOn_isOn_atoms`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03), `M1_carrier_multiplicity` (OWE-04), `M3_step_history_dynamics` (OWE-04).

Edges:

- from `OWE-01` (requires_admission): TwoRelationChangeCost requires Lean core host S0_lean_core_host.
- from `OWE-03` (requires_admission): TwoRelationChangeCost requires additive cost target S5_additive_cost_target (cost = number of changes).
- from `OWE-04` (requires_admission): TwoRelationChangeCost requires carrier multiplicity M1 (atom lists counted with multiplicity) and step history dynamics M3 (sequences of changes).
- from `DER-88` (derives): TwoRelationChangeCost imports the PairExcessCost carrier, Step, Reach, AddReach, size_step, size_le and additions, and states the exact-state minimum equal to size beside its result-level minimum phi.
- from `DER-70` (extends_to): The aggregate potential minimum of AdmissionCount is refined to the exact change minimum equal to size on atom-list states with removal and identification as changes.
- to `DER-144` (derives; DERIVED): Imports TwoRelationChangeCost: IsMin, isMin_unique, addReach_state, and through it the PairExcessCost state, steps, size and del.
- to `DER-146` (derives; DERIVED): Imports TwoRelationChangeCost: addStep_size, and through it the state, the four changes and the identification of PairExcessCost.
- to `OWE-42` (motivates_bridge; OWED): TwoRelationChangeCost carries additivity only with nothing given and leaves the forms with two given names open.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, `lean4/Ninth/{State,Step,Cost,Reach}.lean` (`fewest_changes9`, `shortest_are_additions9`, `cost_adds_up9`, `cost_not_sum_of_parts9`, `result9_iff` and neighbours), with `lean4/Eighth/{Cost,Reach}.lean` as the shape of the additivity. The source uses Mathlib `Finset` sums and `Classical`; this module does not.

Differences from the source, as recorded: list carrier with exact list equality in place of multiplicity functions over a `Finset`; no well-formedness hypothesis for parity (the removal constructor already carries membership); the seventh seed on a part is the restricted change system `StepOn (isOn q)` on `St`, not a separate `Step7`; the source's `cost_adds_up9` is `rfl` on a size field, whereas `cost_adds_up` here is about minima of sequences.

Not carried: the eighth seed with two given names (`costA8_eq`, `reach8_iff_r` in the source; owed as OWE-42), the exchange of relations `swap` and `Reach9.swap`, `results_pair9` as a separate statement, the cycle, symmetry, totality and unboundedness results of `Ninth/Reach.lean`, the embeddings `NSt.ofR`, `Step7.ofR` and `Reach9.proj`.

## §6. Limits and What Is Not Claimed

- The value `g.size` depends on the sum reading of identification and on exact list equality. Under the result reading of DER-88 the value is `phi`, which can be smaller (`exact_vs_result`).
- The comparison class is sequences of the four declared changes at unit cost. The cost target is an admission (`S5_additive_cost_target`).
- Additivity is carried with nothing given (the ninth-seed form). The form with two given names is OWED (OWE-42) and is not claimed.
- `reach_exact_iff` needs its hypothesis on the target atoms; `reach_exact_needs_hp` is the countermodel without it.
- Not claimed: any statement about results up to rearrangement (that is DER-88), any entropy or rate statement, any physical reading.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
