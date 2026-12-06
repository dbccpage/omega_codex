# B015 - Price the apartness-to-observer bridge

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B002](B002_indexed_presentation_observer.md), [B014](B014_relation_polarity_firewall.md)
- **Authority effect:** `None`

## Target statement

Formalize sufficient bridges, countermodels, and the exact constructive logic boundary.

## Invariant

A declared observer and zero test represent Apart exactly only under a proved biconditional,
with all decidability or stability assumptions exposed.

## Boundary

Observer complement representability, symmetry, irreflexivity, and cotransitivity are
separate candidate laws.

## Witness

A finite decidable apartness with a Boolean discriminator.

## Falsifier

A nondecidable or nonstable relation refutes a universal Boolean complement construction.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B015_apartness_observer_bridge.lean`
- GOM_010 v0.2.0 self-contained host: complement of Zero recovers Bool Apart. Does not close this campaign row.

- external 19L57G1 ContactBridge.lean frontier

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Fable's bare A1 witness does not itself produce a total observer or quotient.
