# E005 - Identify the fiber quotient with the presented carrier

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E003](E003_projection_fiber_primitive_difference.md), [E004](E004_split_retraction.md)
- **Authority effect:** `None`

## Target statement

Construct the forward and inverse maps and prove both equivalence laws.

## Invariant

The quotient of X by p-fiber equality is equivalent to M via [x]↦p x and m↦[i m].

## Boundary

The equivalence uses the split law, hence surjectivity of p; it selects no representative
beyond the supplied i.

## Witness

The Bool×Bool first-coordinate split.

## Falsifier

Without a section, a nonsurjective p cannot make the quotient equivalent to all of M.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E005_fiber_quotient_equivalence.lean`

- lean4/shared_kernel/primitive_difference.lean:24-65

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

This equivalence is relative to the supplied presentation, not a canonical presentation of
X.
