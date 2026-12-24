---
id: "DER-186"
code: "COMP-WORDS-REWRITING-BOUNDED-REACH"
title: "Words and Rewriting over Admitted Marks: Separated Alphabets, Renaming, One-Hole Contexts, Decided Bounded Reach with a Sound Verdict, and Supply Growth"
stage: "07_computation"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
placeholder: "C04"
lean_module: "Computation.WordRewriting"
lean_file: "../../../fm/lean/Math/Computation/WordRewriting.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_word_rewriting_verification.json"
parents:
  - "OWE-01"
  - "DER-182"
children:
  - "OWE-56"
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_word_rewriting_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-186: Words and Rewriting over Admitted Marks: Separated Alphabets, Renaming, One-Hole Contexts, Decided Bounded Reach with a Sound Verdict, and Supply Growth

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

In ../../../fm/lean/Math/Computation/WordRewriting.lean (core-only reconstruction of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d:fm/lean/Studies/GenesisComputation.lean sections C1 to C4, following atlas/ANA-670-MARK-TO-COMPUTATION/papers/computation_proofs.md sections 1.0 to 1.5 and 1.10; Step, Reach and inRules imported from Computation.Rewriting; layer operational specification, with a formal distinction (unary separation) and a structural obstruction (no closed bound for a regime reaching every length)): C1: on the legacy custody copy of the Genesis event semantics stepE, data i, j of a regime are unarily separated if some admitted unary form has an instance at exactly one of them; the test is a search over the explicit list of form indices and is decidable (unarySep_iff, pairwiseSeparated_iff); for every n the canonical regime with n data, n-1 unary forms and the instances (i,[i]) for i < n-1 is pairwise separated (canonicalRegime_pairwise, canonicalRegime_forms_length; n = 4 also decided, canonicalRegime_four_pairwise_decide) and is reached by stepE from the empty regime through the explicit history of n datum admissions, n-1 unary form admissions and the n-1 diagonal instances, of length n + 2(n-1) (canonicalRegime_replay, canonicalHistory_length); a regime with no forms collapses every pair (collapsed_of_no_forms, two_data_without_forms_collapsed). C2: a letter map carries steps and reaches to steps and reaches under the image rules (Step.map_step, Reach.map_reach); for an injective map every step or reach from a renamed word is the image of one from the source and a reach between renamed words comes from a reach (Step.exists_step_of_map, Reach.exists_reach_of_map, Reach.of_map), and the constant map on Bool shows injectivity is needed (of_map_needs_injective). A Genesis context List (Option a) has exactly one hole iff it is u, hole, v (oneHole_iff_split, holes_ofSplit), the split is unique (ofSplit_injective) and plugging d gives u ++ [d] ++ v (plug1_ofSplit, plug1_ofSplit_context). C3: for a list of letters, wordsLE letters L is an explicit list whose members are the words of length at most L when every letter is listed (mem_wordsLE), of length powSum k L = sum_{i<=L} k^i with k the number of listed letters (length_wordsLE, powSum_eq_sum), and duplicate-free for a duplicate-free alphabet (wordsLE_nodup; a repeated letter gives duplicates, wordsLE_dup_letter); the successor list of a finite rule list is exactly the one-step relation (mem_succList); bounded reach is decided by an explicit Bool search, the endpoints of bounded walks with at most N+1 nodes for N the number of bounded words, correct both ways over a complete enumeration with no bound hypothesis on the start (decideReachB_iff, mem_reachSet), sufficiency by loop removal and a constructive pigeonhole (Walk.nodup_shortcut, nodup_length_le_of_subset), and an incomplete enumeration misses a two-step reach (decideReachB_needs_complete); the closure test includes the start guard |a| <= L, so a start longer than L is never closed; the three-valued verdict is sound for every start: reachable gives a reach (verdict_reachable_sound, no hypothesis), unreachable gives no reach at any length when the alphabet is complete (verdict_unreachable_sound, no bound hypothesis on the start; countermodel verdict_unreachable_needs_complete), boundExceeded means |a| > L or comes with a word on the search list, a bounded reach to it and a step to a word longer than L (verdict_boundExceeded_witness); at L = 1 the start [t,t] with the one rule [t,t] -> [f] reaches [f] with no bounded reach and gets boundExceeded (long_start_shrink_verdict), and a growing Bool regime whose search list has no successor beyond L = 1 < |a| = 2 gets boundExceeded, not unreachable, on a reachable target (long_start_grow_verdict); inside the bound the search list holds only listed words (reachSet_subset_wordsLE; the start bound is needed, reachSet_subset_needs_bound); every reach is a bounded reach at some bound L >= |a| (Reach.exists_bound), and a closed search makes reach and bounded reach agree (reach_iff_reachB_of_closed). If a regime reaches words of every length from a, it is closed at no bound and its verdict is never unreachable (not_closed_of_unbounded, verdict_ne_unreachable_of_unbounded; growRules_unbounded), and a growing Nat regime closed under an empty letter list shows completeness is needed (not_closed_needs_complete). C4: k datum admissions raise the data count by exactly k, so every count is reached from the empty regime (replay_admitDatum_replicate, genesis_unbounded_admission), and no event or history lowers it (stepE_data_mono, replayE_data_mono); for natural sequences with s(n+1) = s n - d n + b n and d n < b n, s n >= s 0 + n (supply_growth), the births b n are an input, and with d = b = 0 the bound fails (supply_growth_needs_births); with d <= s and d <= b the step is exactly s + (b - d) (supply_step_exact, each hypothesis with a countermodel). Differences from the legacy: Finset closure replaced by a list search with fuel and loop removal; succB gives no successor to a word longer than L and the closure test carries the start guard, so the decision and the unreachable verdict need no bound hypothesis on the start, and for a start longer than L the verdict is boundExceeded unless b = a, where the legacy verdict can be reachable (through an unbounded first step) or unreachable; the legacy hypothesis d n <= s n of supply_growth is dropped because the conclusion does not need it under truncated subtraction; Finset.card statements are restated as list lengths and Nodup. Admissions: Lean core host, the Genesis event semantics stepE (declared custody copy), a declared rule list over a mark type with decidable equality, an enumerated alphabet (completeness and no-duplicates as explicit hypotheses where used), a declared length bound, supplied births. No minimum is claimed: n-1 forms is the cost of the construction, and the fuel is sufficient, not least. OPEN/OWED: unbounded fresh-mark supply stays the declared property UnboundedSupply (O06); the right-runner instance is slice C05; the identity convention, Mark2, the context counts and the atlas 1.3 arity count |u|+|v| = a-1 are not carried.

## §2. Lean Correspondence

Module `Computation.WordRewriting` in `../../../fm/lean/Math/Computation/WordRewriting.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_word_rewriting_verification.json`: 91 theorems, axiom tally Quot.sound, propext: 45; none: 15; propext: 31. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED):

- `unarySep_iff`
- `pairwiseSeparated_iff`
- `canonicalRegime_pairwise`
- `canonicalRegime_forms_length`
- `canonicalRegime_four_pairwise_decide`
- `canonicalRegime_replay`
- `canonicalHistory_length`
- `collapsed_of_no_forms`
- `two_data_without_forms_collapsed`
- `separated_not_collapsed`
- `Step.map_step`
- `Reach.map_reach`
- `Step.exists_step_of_map`
- `Reach.exists_reach_of_map`
- `Reach.of_map`
- `of_map_needs_injective`
- `plug1_ofSplit`
- `holes_ofSplit`
- `oneHole_iff_split`
- `ofSplit_injective`
- `plug1_ofSplit_context`
- `mem_wordsLE`
- `powSum_eq_sum`
- `length_wordsLE`
- `wordsLE_nodup`
- `wordsLE_dup_letter`
- `mem_succList`
- `stepB_iff_mem_succB`
- `Walk.nodup_shortcut`
- `nodup_length_le_of_subset`
- `mem_layer`
- `reachB_iff_walk`
- `mem_reachSet`
- `decideReachB_iff`
- `reachSet_subset_wordsLE`
- `closedB_iff`
- `ReachB.reach`
- `Reach.exists_bound`
- `closed_reach`
- `reach_iff_reachB_of_closed`
- `verdict_reachable_sound`
- `verdict_unreachable_sound`
- `verdict_boundExceeded_witness`
- `long_start_shrink_verdict`
- `long_start_grow_verdict`
- `reachSet_subset_needs_bound`
- `decideReachB_needs_complete`
- `verdict_unreachable_needs_complete`
- `closed_bounds_reach`
- `not_closed_of_unbounded`
- `verdict_ne_unreachable_of_unbounded`
- `growRules_unbounded`
- `not_closed_needs_complete`
- `replay_admitDatum_replicate`
- `genesis_unbounded_admission`
- `stepE_data_mono`
- `replayE_data_mono`
- `supply_step_exact`
- `supply_step_needs_discharge_bound`
- `supply_step_needs_births_cover`
- `supply_growth`
- `supply_growth_needs_births`

All 91 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`.

Named modelling inputs (hypotheses or declared carriers, not Lean axioms):

- S0_lean_core_host
- EventSemantics (legacy custody copy of stepE)
- DeclaredRules (finite rule list over a mark type with DecidableEq)
- EnumeratedAlphabet (letters list; completeness and Nodup as explicit hypotheses where used)
- DeclaredBound (word-length bound L)
- SuppliedBirths (b n is an input of the recurrence)

Edges:

- from `OWE-01` (requires_admission): DER-186 names S0_lean_core_host, provided by OWE-01.
- from `DER-182` (derives): imports Computation.Rewriting and uses Step, Reach and Irreducible.
- to `OWE-56` (motivates_bridge, OWED host admission): Unbounded fresh-mark supply for unbounded computation (host admission). a regime reaching every length is closed at no bound; births are an input.

## §4. Legacy Differences and Falsification Boundary

Finset/Fintype/Relation.ReflTransGen replaced by lists and explicit inductive closures; reachN stabilisation replaced by the layer search with fuel the number of bounded words and a loop-removal plus constructive pigeonhole argument (core List.Nodup.length_le_of_subset uses Classical.choice); succB gives no successors to over-long words (legacy sB does not test the source length), so the search list is exactly ReachB (unchanged from the legacy) and decideReachB_iff needs no a.length <= L hypothesis; Closed/closedB carry the start guard a.length <= L, so verdict_unreachable_sound, closed_reach, closed_bounds_reach, not_closed_of_unbounded and verdict_ne_unreachable_of_unbounded hold with no start-bound hypothesis; the verdict differs from the legacy only for |a| > L, where it is reachable only for b = a and boundExceeded otherwise: on [t,t] -> [f] at L = 1 the new verdict for [f] is boundExceeded, the legacy one reachable (long_start_shrink_verdict), and the price is that a stuck long start never gets unreachable; verdict_boundExceeded_witness gains the disjunct L < a.length; canonicalRegime_replay added (the legacy states separation of the raw canonical regime only); card_wordsLE restated as length_wordsLE plus wordsLE_nodup; reachSet_card_le restated as reachSet_subset_wordsLE; supply_growth drops the unneeded legacy hypothesis d n <= s n, which is carried in supply_step_exact instead; countermodels added for injectivity, completeness, the start bound of reachSet_subset_wordsLE and the births; Mark2, IdentityConvention, firstSeparationHistory (TFQ-0381 is related, not used), allCtxs counts, the atlas 1.3 arity count, the runner instance (C05) and binary coding (C02) not carried. Legacy Step.map, Reach.map, Step.exists_of_map, Reach.exists_of_map are named Step.map_step, Reach.map_reach, Step.exists_step_of_map, Reach.exists_reach_of_map, and ReachB.trans/ReachB.head are ReachB.trans_bounded/ReachB.head_bounded, so every theorem short name is distinct (also from Computation.Rewriting); all theorems are public and start at column 0.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_word_rewriting_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
