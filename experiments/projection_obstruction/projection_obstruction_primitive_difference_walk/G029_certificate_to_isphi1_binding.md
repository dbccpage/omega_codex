# G029 - Bind exact certificates to IsPhi1

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [D010](D010_weighted_l1_gauge.md), [G015](G015_primal_dual_certificate.md)
- **Authority effect:** `None`

## Target statement

Prove the one-line semantic bridge with exact parameter binding.

## Invariant

A sound primal-dual certificate constructs the exact IsPhi1 witness expected by the
conditional Phi theorems for the same matrix, weights, and residual.

## Boundary

Certificate soundness is instance-level; universal attainment and solver completeness remain
D011.

## Witness

Translate the existing two-edge certificate into IsPhi1.

## Falsifier

A certificate for a different matrix or weight digest is rejected.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G029_certificate_to_isphi1_binding.lean`

- lean4/research_programs/000_witnessed_difference/phi1_primal_dual_certificate.lean
- finite_cochain_complex.lean:266-366

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Certificate soundness does not prove every instance has a certificate.
