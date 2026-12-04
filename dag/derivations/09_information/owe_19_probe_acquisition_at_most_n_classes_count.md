---
id: "OWE-19"
code: "PROBE-ACQUISITION-AT-MOST-N-CLASSES-COUNT"
title: "Probe acquisition count under an at-most-N-classes promise: N(N-1)/2 + (n-N)(N-1) for every n and N"
stage: "09_information"
spine_rung: 4
status: "OWED"
status_detail: "OPEN_PROOF_OBLIGATION"
parents:
  - "DER-122"
  - "DER-101"
children:
rust_checks:
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-19: Probe acquisition count under an at-most-N-classes promise: N(N-1)/2 + (n-N)(N-1) for every n and N

## §1. What Is Owed

**Claim label: OWED (OPEN_PROOF_OBLIGATION).** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

For all `1 ≤ N ≤ n`, let `A(n, N)` be the actors `p : Nat → Nat` that have at most `N` classes on `0 … n − 1` (the class count read as `FamilyKnowledge.information` on the range, at most `N`).

**The owed minimum.** Task: produce an evaluator sharp on `0 … n − 1` for every actor in `A(n, N)`. Comparison class: adaptive equality-probe protocols with an external rule building the evaluator from the final transcript. Cost measure: the number of probes asked, in the worst case over `A(n, N)`. Owed value:

    N(N − 1)/2 + (n − N)(N − 1),

which is `promisedCount n N` of `fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean`. Both halves are owed: an upper bound from a protocol that compares each new point with one representative of each known class, and a lower bound from an adversary.

In the same row the node also owes: the "exactly `N` classes" family has the same count for every `N < n`.

Admission, until discharged: protocol and rule are supplied external functions, the promise is a hypothesis predicate on actors, `DecidableEq` on `Nat`. Until then the count may not be cited for any `n` or `N` outside the finite model.

## §2. Why It Is Owed and What Is Already Carried

**Why it is owed.** DER-122 settles the unpromised case, where the adversary may use any actor: the cost is `n(n − 1)/2`. Under a promise the adversary is restricted, and the merge adversary of DER-122 no longer applies as it stands: merging two classes of the identity is allowed, but the identity itself has `n` classes and is outside `A(n, N)` when `N < n`. A separate adversary argument and a separate protocol are needed, and neither is carried.

**What is carried (DER-122).**

- The unpromised worst-case cost: `acquisition_cost_exact`, with the lower half `lower_bound` and its corollaries. At `N = n` the family `A(n, n)` is every actor, and the owed formula reads `n(n − 1)/2`, which agrees with the carried value.
- The definition `promisedCount (n N : Nat) : Nat := N * (N - 1) / 2 + (n - N) * (N - 1)`.
- `promised_count_refuted`: at `n = N = 2` the promised count is 1, while for the family of actors with exactly two classes on `[0, 1]` the identity verdict is sharp with zero probes. This refutes the exactly-`N` reading on the diagonal, which is why the node states the exactly-`N` claim for `N < n` only.

**What exists only as finite evidence.**

- DER-171 (script `scripts/check_probe_acquisition_census.py`) computes the game value under the partition-fixing criterion for `n ≤ 6`. For "at most `N` classes" the value equals the owed formula in all 21 cells `1 ≤ N ≤ n ≤ 6`. For "exactly `N` classes" it equals the formula for `N < n ≤ 6` and is 0 on the diagonal.
- The source checked the at-most-`N` value only in a finite game model for `n ≤ 6`.

A caution on the evidence: the computation's criterion is partition fixing, and the owed statement is about sharp evaluators built by a rule. Passing from one to the other is itself owed (OWE-18). So even at `n ≤ 6` the computation is evidence for the count and is not an instance of the owed statement.

## §3. What Would Discharge It

Either of the following, as stated in the node:

1. A core-only Lean theorem for all `n` and `N` stating the equality of §1, both bounds.
2. A carried countermodel at some `(n, N)`.

Work a discharge would have to supply: the promise as a predicate on actors that the lower-bound quantifier respects; a protocol comparing each new point with one representative of each known class, with its probe count bounded by the formula (once `N` classes are known, the last comparison for a new point can be skipped, which is where `(n − N)(N − 1)` comes from); an adversary that stays inside `A(n, N)` and forces that many probes; and a rule producing the sharp evaluator from the protocol's transcript. For the exactly-`N` clause, the same with the family restricted, for `N < n`.

## §4. Admissions and Neighbours

Admission defined by this node: `at_most_n_probe_count_terms`.

Admissions named in the DAG: `at_most_n_probe_count_terms` (OWE-19).

Edges:

- from `DER-122` (motivates_bridge): The merged module carries the unpromised cost and the exactly-N refutation at n = N = 2, and leaves the promised count for general n and N open.
- from `DER-101` (motivates_bridge): The class count under a promise is read through the information of a family on the range carried in the family-knowledge module.

## §5. Source Provenance and Differences from the Source

Recorded in the node: 19L57G1 at revision `217130a`, `research/actor_institution/CLAIMS.md` rows AI-19c and AI-19o, and `model.py` function `acquisition_values`. The integration record is `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`.

## §6. Limits and What Is Not Claimed

- This paper derives nothing. It records an open obligation.
- The parenthetical explanation of the term `(n − N)(N − 1)` in §3 is a reading of the candidate protocol and has not been checked in Lean.
- Not claimed: the formula for any `(n, N)` as a theorem; any closed form for `n ≥ 7`; that the exactly-`N` and at-most-`N` families agree off the diagonal beyond `n ≤ 6`.
- The owed statement is a worst-case probe count. It is not an entropy or a rate.

## §7. Discrepancies between the DAG Text and the Lean

None found. `promisedCount`, `acquisition_cost_exact`, `lower_bound` and `promised_count_refuted` are declared in `fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean`, and the definition of `promisedCount` there is the formula of the node. The DER-171 run made for its paper reproduces the 21-cell agreement the node cites.
