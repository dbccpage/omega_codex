---
id: "OWE-18"
code: "PROBE-ACQUISITION-TRANSCRIPT-EVALUATOR-CONVERSE"
title: "Evaluator computed from a partition-fixing probe transcript, sharp for every consistent actor"
stage: "09_information"
spine_rung: 4
status: "OWED"
status_detail: "OPEN_PROOF_OBLIGATION"
parents:
  - "DER-122"
children:
rust_checks:
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-18: Evaluator computed from a partition-fixing probe transcript, sharp for every consistent actor

## §1. What Is Owed

**Claim label: OWED (OPEN_PROOF_OBLIGATION).** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

A rule `R : Tr → Eval` on the carrier of DER-122 (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean`), computed from the transcript alone, such that

    for every n and every transcript T with Fixes n T, and every actor p with Consistent T p:  Sharp n (R T) p.

Here `Fixes n T` says any two actors consistent with `T` induce the same partition on `0 … n − 1`, and `Sharp n E p` says `E x y = true ↔ p x = p y` for all `x, y < n`.

The candidate rule named in the node is the verdict "same class" of the equivalence closure of the pairs that the transcript answered "same".

The owed item is the rule as a function of the transcript. An evaluator read off one chosen consistent actor is not computed from `T` and does not count.

Admission, until discharged: sharpness of the closure evaluator on every partition-fixing transcript, with the equivalence closure of a finite list of pairs as a computed `Bool` relation on `Nat`. Until then, `Fixes` may not be cited as sufficient for acquisition by a transcript-computed evaluator outside the complete-table case.

## §2. Why It Is Owed and What Is Already Carried

**Why it is owed.** DER-122 carries one direction only. Its theorem `acquires_implies_fixes` says: if some evaluator `E` is sharp for every actor consistent with `T`, then `Fixes n T`. That is the necessity half. The other direction asks for more than the logical converse: it asks that the sharp evaluator be produced from `T` by a fixed rule. If one may pick a consistent actor and read its partition, an evaluator exists trivially whenever a consistent actor exists, but that evaluator depends on the pick and not on the transcript. In a core-only setting such a pick would also have to be made without `Classical.choice`.

**What is carried (DER-122).**

- `acquires_implies_fixes (n) (T) (E) (hyp : ∀ p, Consistent T p → Sharp n E p) : Fixes n T`.
- `empty_transcript_fixes_nothing : ¬ Fixes 2 []`, the fixture showing the hypothesis is not idle.
- The complete-table case: `complete_table_acquires`, with the transcript-computed evaluator `sameT`: `Sharp n (sameT (runP (scripted (allPairs n)) p (allPairs n).length)) p`. Here the rule is a function of the transcript and is sharp, but only for the scripted table of all pairs.

**What exists only as finite evidence.** The source checks the candidate closure rule in a finite model, on transcripts over `n ≤ 5` points that ask each pair at most once (source row AI-18c). That check is not carried in Omega as a theorem. DER-171 computes probe costs under the fixing criterion and does not construct the evaluator.

**Why `sameT` is not yet the answer.** `sameT T a b` is true when `a = b` or the transcript holds an entry on the pair `{a, b}` answered "same". It does not close under transitivity. On a partition-fixing transcript that never asks a pair directly, the pair's verdict has to come from a chain of answers, which is what the closure candidate adds.

## §3. What Would Discharge It

Either of the following, as stated in the node:

1. A Lean definition of `R` whose axiom report stays within `propext` and `Quot.sound` (so `R` is not obtained by choosing a consistent actor), together with the statement of §1 for all `n` and `T`.
2. A carried countermodel: an `n` and a transcript `T` with `Fixes n T` on which the candidate rule is not sharp for some consistent actor.

Work a discharge would have to supply: a computed equivalence closure of a finite list of pairs as a `Bool` relation on `Nat`; soundness (pairs joined by the closure are equal under every consistent actor); and completeness under `Fixes` (pairs equal under a consistent actor are joined by the closure). Completeness is the step that uses `Fixes`: if two points were not joined, one would need a consistent actor separating them and another merging them, contradicting `Fixes`. Transcripts that have no consistent actor at all need a decision on how the statement reads (it is then vacuous as written).

## §4. Admissions and Neighbours

Admission defined by this node: `transcript_evaluator_converse_terms`.

Admissions named in the DAG: `transcript_evaluator_converse_terms` (OWE-18).

Edges:

- from `DER-122` (motivates_bridge): The module carries the necessity half and the complete-table case and lists the transcript-computed converse as open.

## §5. Source Provenance and Differences from the Source

Recorded in the node: 19L57G1 at revision `217130a`, `research/actor_institution/CLAIMS.md` rows AI-18c (the finite check) and AI-18o (the open cell). The integration record is `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`, which states that this node also carries the candidates "converse of `acquires_implies_fixes`" and "probe-acquisition owed cells" of the same unit.

## §6. Limits and What Is Not Claimed

- This paper derives nothing. It records an open obligation.
- The sketch of work in §3 is a reading of what a discharge needs; it is not a derivation and has not been checked in Lean.
- Not claimed: that the closure candidate is sharp on every partition-fixing transcript; that it fails; any cost statement for building the evaluator.
- The owed statement is about deterministic transcripts of unit-cost equality probes on the DER-122 carrier, and about nothing else.

## §7. Discrepancies between the DAG Text and the Lean

None found. The node cites `acquires_implies_fixes`, `empty_transcript_fixes_nothing` and `complete_table_acquires`; all three are declared in `fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean` with the statements quoted above.
