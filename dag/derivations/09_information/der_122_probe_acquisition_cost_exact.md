---
id: "DER-122"
code: "L57-PROBE-ACQUISITION-COST-EXACT"
title: "Probe Acquisition: Exact n(n-1)/2 Worst-Case Cost, Lower Bound and Complete-Table Sufficiency"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.ProbeAcquisition"
lean_file: "fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_probe_acquisition_verification.json"
parents:
  - "DER-101"
  - "DER-08"
  - "OWE-01"
  - "OWE-03"
children:
  - "DER-171"
  - "OWE-18"
  - "OWE-19"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_probe_acquisition_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-122: Probe Acquisition: Exact n(n-1)/2 Worst-Case Cost, Lower Bound and Complete-Table Sufficiency

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification (a protocol grammar with a cost count), with a structural obstruction as its lower half. Nothing here is a performed witnessing.

**The model.** An actor is a function `p : Nat → Nat` read on the range `0 … n − 1`; what matters is the partition it induces (which points get equal values). One probe asks, for a pair `(x, y)`, whether `p x = p y`, and costs one. A protocol `pol : Proto` chooses the next probe from the transcript so far (it is adaptive) and sees the actor only through the answers; `runP pol p k` is the transcript after `k` rounds. A rule `rl : Tr → Eval` builds from the final transcript an evaluator, a verdict function `Nat → Nat → Bool` read as "same class". The evaluator is sharp for `p` (`Sharp n E p`) when for all `x, y < n`, `E x y = true ↔ p x = p y`.

**The minimum.** Task: for every actor on the range `n`, produce an evaluator sharp for it on `0 … n − 1`. Comparison class: every adaptive equality-probe protocol together with every external rule from transcripts to evaluators. Cost measure: the number of probes, in the worst case over actors. Value: `n(n − 1)/2`, the number of unordered pairs.

- Lower bound (Part A): for every protocol, every rule and every `k` below the number of pairs, some actor is not sharply acquired after `k` rounds.
- Attainment (Part B): the scripted complete table of all pairs, read by the fixed rule `sameT`, is sharp for every actor.

**Also derived.** An evaluator that is sharp for every actor consistent with a transcript forces the transcript to fix the partition (necessity only). The bound is about every actor on the range: for a fixed two-member family one probe suffices. The promised count for the "exactly `N` classes" family is refuted at `n = N = 2`.

## §2. Derivation

Step 1 (transcripts depend only on answers). `run_congr`: if `p'` answers every entry of `runP pol p k` as `p` does, then `runP pol p' k = runP pol p k`.

Step 2 (counting pairs). `allPairs_length`: `2 * (allPairs n).length = n * (n - 1)`. `uncovered_pair`: a transcript `T` with `T.length < (allPairs n).length` leaves some `x < y < n` with `asked T x y = false`. The count reuses the choice-free `nodup_length_le` of DER-101, with pairs coded as two-element lists.

Step 3 (the merge adversary). `mergeAct x y` sends `y` to `x` and fixes every other point; off the pair `{x, y}` it answers like the identity (`merge_agrees`). `lower_bound`: if the identity's transcript after `k` rounds is shorter than the number of pairs, there are `x < y < n` with `runP pol (mergeAct x y) k = runP pol (fun z => z) k`. The identity and the merge actor have different partitions and the same transcript.

Step 4 (no acquisition below the bound). `no_acquisition_below_bound`: under the same hypothesis, for every rule `rl`, `∃ p, ¬ Sharp n (rl (runP pol p k)) p`. `no_acquisition_in_fewer_steps`: the same from `k < (allPairs n).length`. `no_acquisition_below_half_square`: the same from `2 * k < n * (n - 1)`. `transcripts_silent_below_bound`: two actors with equal transcripts and some `x, y < n` with `p x = p y` and `p' x ≠ p' y`. `lower_bound_instance` shows the hypothesis is satisfiable.

Step 5 (sufficiency). `complete_table_acquires`: `Sharp n (sameT (runP (scripted (allPairs n)) p (allPairs n).length)) p` for every `n` and `p`.

Step 6 (the exact cost). `acquisition_cost_exact (n)`:

    (∀ pol rl k, k < (allPairs n).length → ∃ p, ¬ Sharp n (rl (runP pol p k)) p)
    ∧ (∃ pol rl, ∀ p, Sharp n (rl (runP pol p (allPairs n).length)) p)
    ∧ 2 * (allPairs n).length = n * (n - 1).

The bound is attained at `k = n(n − 1)/2`, so the strict inequality of the lower half cannot be relaxed.

Step 7 (fixtures and the necessity half). `fixed_family_cheap`: for the family `{id, mergeAct 0 1}` on two points, one probe gives a sharp evaluator for both and distinguishes their transcripts. `acquires_implies_fixes`: if `E` is sharp for every `p` with `Consistent T p`, then `Fixes n T` (any two consistent actors have the same partition on the range). `empty_transcript_fixes_nothing`: `¬ Fixes 2 []`. `promised_count_refuted`: `promisedCount 2 2 = 1`, yet the identity verdict is sharp for every actor with exactly two classes on `[0, 1]`, so zero probes suffice there; the class count is read as `FamilyKnowledge.information [0, 1] [p] = 2`.

## §3. Lean Correspondence

Module `WitnessedDifference.ProbeAcquisition` in `fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_probe_acquisition_verification.json`: the receipt records 32 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 18; none: 4; propext: 10. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 32 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `run_congr`
- `allPairs_length`
- `uncovered_pair`
- `lower_bound`
- `no_acquisition_below_bound`
- `no_acquisition_in_fewer_steps`
- `no_acquisition_below_half_square`
- `transcripts_silent_below_bound`
- `complete_table_acquires`
- `acquisition_cost_exact`
- `fixed_family_cheap`
- `acquires_implies_fixes`
- `empty_transcript_fixes_nothing`
- `lower_bound_instance`
- `promised_count_refuted`

Supporting statements bound to the node: `isPair_iff`, `asked_iff`, `run_succ_none`, `run_succ_some`, `run_mono`, `run_length_le`, `run_consistent`, `merge_agrees`, `merge_merges`, `mem_allPairs`, `nodup_range_n`, `allPairs_nodup`, `all_or_witness`, `run_scripted`, `run_complete`, `sameT_full`, `classes_two_iff`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03).

Edges:

- from `DER-101` (derives): Imports FamilyKnowledge: nodup_length_le for the uncovered-pair count, information for the exact-N refutation.
- from `DER-08` (extends_to): sits beside the quotient-refinement round bound; no import; adds an adaptive probe lower bound.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-03` (requires_admission): The cost is a count of probes and the bound is a minimum of that count.
- to `DER-171` (derives; DERIVED): The finite computation instantiates 3 statements of this module at a stated bound and extends none of them beyond it.
- to `OWE-18` (motivates_bridge; OWED): The module carries the necessity half and the complete-table case and lists the transcript-computed converse as open.
- to `OWE-19` (motivates_bridge; OWED): The merged module carries the unpromised cost and the exactly-N refutation at n = N = 2, and leaves the promised count for general n and N open.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, `research/actor_institution/lean/ResearchActorInstitution/Acquisition.lean` (`run_congr`, `uncovered_pair`, `lower_bound`, `no_acquisition_below_bound`, `complete_table_acquires`, `acquisition_cost_exact`, `acquires_implies_fixes`, `empty_transcript_fixes_nothing` and neighbours), with the prose of `textbook/institutions/units/12` to `15`. It imports `WitnessedDifference.FamilyKnowledge` (DER-101).

Differences from the source, as recorded: the evaluator is a verdict function, not the source's list of views; so the lower bound is stronger in form (it covers any verdict function) and the sufficiency half is the weaker readout `sameT`, not the source's one-view-per-datum table. Counts and carriers are rebuilt locally. The exact-`N` refutation is decided at `n = N = 2` only; the source's remark that it holds at every `n = N ≤ 6` was a model run and is not carried in Lean (DER-171 observes it by computation).

Named modelling inputs without a catalogue key (not Lean axioms): the probe grammar (one probe is the question `p x = p y`, cost one); protocol and rule as supplied external functions with no restriction; the chosen carrier `Nat → Nat` on `0 … n − 1`; the evaluator as a verdict function; `DecidableEq` on `Nat`; the shared datum index between protocol and actor.

## §6. Limits and What Is Not Claimed

- The value `n(n − 1)/2` is for the task "every actor on the range". It is not the cost for a restricted family of actors: `fixed_family_cheap` and `promised_count_refuted` are the fixtures, and the count under an at-most-`N` promise is owed (OWE-19).
- `acquires_implies_fixes` is necessity only. The converse, an evaluator computed from a partition-fixing transcript by a rule, is owed (OWE-18). `Fixes` may not be cited as sufficient outside the complete-table case.
- The comparison class is what the quantifier over `Proto` covers: deterministic adaptive protocols with unit-cost equality probes. No claim is made for randomized protocols or other probe grammars.
- Not carried (OPEN): the view-count bound `log_views` of the source and its companions, a finite table encoding of signatures, the refutation for `n = N` up to 6 as Lean statements.
- This is a counting bound on probes. It is not an entropy or rate statement, and Shannon's source coding bound is not recovered in this node.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
