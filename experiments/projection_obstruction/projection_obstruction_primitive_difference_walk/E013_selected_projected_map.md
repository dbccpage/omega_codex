# E013 - Define the selected projected map

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E004](E004_split_retraction.md), [E007](E007_ambient_dynamics.md)
- **Authority effect:** `None`

## Target statement

Define S and prove only its typing and section agreement.

## Invariant

S=p∘T∘i is a well-typed endomap of M for every supplied split and T.

## Boundary

S exists even when T fails fiber congruence and hence is not a quotient-level dynamics.

## Witness

Compute S in the Bool split.

## Falsifier

Choose same-fiber x off the section with S(p x)≠p(Tx).

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E013_selected_projected_map.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:260-265

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Existence of S is not descent.
