# A005 - Declare canonical homes and deduplicate mirrors

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A001](A001_freeze_source_revisions.md), [A002](A002_reconcile_manifests.md)
- **Authority effect:** `None`

## Target statement

Choose canonical homes, generate mirrors, and forbid independent edits to generated copies.

## Invariant

Each admitted theorem has one canonical source identity; mirrors are generated and
byte-checked or removed.

## Boundary

The prefixed and unprefixed PO files and the paper mirror currently duplicate only subsets
and drift in manifests.

## Witness

A mirror regeneration produces byte-identical files and one stable canonical theorem
identifier.

## Falsifier

Editing a mirror directly or resolving two different sources under one identifier fails the
parity gate.

## Current evidence

- lean4/research_programs/004_projection_obstruction
- omega_research/programs/004_projection_obstruction/000_projection_obstruction/lean4

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Filename similarity is not theorem identity.
