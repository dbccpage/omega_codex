# J010 - Issue a reproducible release receipt

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A001](A001_freeze_source_revisions.md), [A003](A003_root_lean_builds.md), [A004](A004_bind_axiom_receipts.md), [J007](J007_source_claim_bijection.md)
- **Authority effect:** `None`

## Target statement

Generate a content-addressed release manifest and independent replay report.

## Invariant

The release binds commit, toolchains, source inventory, build graph, theorem statements,
axioms, tests, artifacts, and paper hashes.

## Boundary

Timestamps remain observational metadata outside deterministic content IDs.

## Witness

Independent replay from a clean checkout reproduces every deterministic ID and report.

## Falsifier

Changing any source, parent, environment, validator, or artifact invalidates verification.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J010_release_receipt.lean`

- lean4/research_programs/000_witnessed_difference/000_witnessed_difference_manifest.json
- lean4/research_programs/004_projection_obstruction/004_projection_obstruction_manifest.json

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

A valid release receipt is not a truth oracle or promotion authorization.
