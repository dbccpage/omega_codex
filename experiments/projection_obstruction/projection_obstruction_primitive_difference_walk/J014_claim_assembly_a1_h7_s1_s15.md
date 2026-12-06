# J014 - Assemble every paper and support claim exactly once

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A008](A008_repair_claim_identifiers.md), [J007](J007_source_claim_bijection.md)
- **Authority effect:** `None`

## Target statement

Repair and generate the complete claim assembly after all branch audits.

## Invariant

Every Main Claim, A1-H7 claim, and S1-S15 support obligation maps exactly once to proved,
conditional, open, superseded, or quarantined evidence.

## Boundary

Missing identifiers and many-to-one collisions fail the build; H4 and S7/S9/S12 are
explicit.

## Witness

A generated matrix covers the full ledger ID set with stable statement hashes.

## Falsifier

Deleting one row or shifting one observer ID makes validation fail.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J014_claim_assembly.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction_claim_ledger.md
- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction_claim_ledger.yaml

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Coverage of IDs does not upgrade OPEN claims.
