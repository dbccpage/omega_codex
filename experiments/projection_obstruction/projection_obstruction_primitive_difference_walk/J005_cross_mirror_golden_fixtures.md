# J005 - Create cross-language golden fixtures

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A004](A004_bind_axiom_receipts.md), [A010](A010_freeze_falsifier_suite.md)
- **Authority effect:** `None`

## Target statement

Define canonical schemas and parity tests for each finite fixture.

## Invariant

Canonical finite objects serialize identically and produce matching truth tables in
Lean-facing data and the deterministic mirror.

## Boundary

The mirror is evidence of implementation parity, not an independent proof of the Lean
theorem.

## Witness

Bool quotient, three-cell boundary, finite LP certificate, and four projection
countermodels.

## Falsifier

Mutating field order, basis order, or one result bit invalidates the golden hash or semantic
replay.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J005_cross_mirror_golden_fixtures.lean`

- lean4/shared_kernel/primitive_difference.lean
- lean4/research_programs/000_witnessed_difference/phi1_primal_dual_certificate.lean

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Byte parity does not establish that the shared interpretation is correct.
