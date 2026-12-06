# B014 - Separate apartness from zero-equivalence polarity

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B003](B003_raw_zero_relation.md), [B013](B013_positive_apartness_witness.md)
- **Authority effect:** `None`

## Target statement

Create disjoint types or namespaces for positive difference and observational zero
relations.

## Invariant

Apart x y and ZeroRel x y are different predicates until an explicit complement or
incompatibility law connects them.

## Boundary

Constructive negation, decidability, and double-negation stability are visible whenever
complement language is used.

## Witness

On finite Bool, Apart is inequality and ZeroRel is equality.

## Falsifier

Equivalence-closing Apart identifies witnessed-different points, demonstrating the polarity
error.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B014_polarity_firewall.lean`
- GOM_010 v0.2.0 self-contained host: polarities disagree on `(false, true)`. Does not close this campaign row.

- external 19L57G1 ContactBridge frontier
- lean4/shared_kernel/primitive_difference.lean:24-43

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The shared English word difference does not license swapping predicate polarity.
