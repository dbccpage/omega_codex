# F004 - Define the covering-edge defect map

- **Evidence status:** `PAPER_ONLY`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F002](F002_banach_fibers_restrictions.md), [F003](F003_section_and_edge_spaces.md)
- **Authority effect:** `None`

## Target statement

Formalize the dependent d0 definition and its typing proof.

## Invariant

For e:a→b, (d0 s)_e=r_e(s_b)-s_a is an element of the source fiber F(a).

## Boundary

Subtraction and the direction of restriction are explicit; dependent fibers must not be
collapsed by notation.

## Witness

Identity restrictions on equal rational fibers.

## Falsifier

Reverse the restriction direction or remove subtraction to make the formula ill-typed.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F004_covering_edge_d0.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:225-240

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A degree-zero defect map alone is not a full cochain differential.
