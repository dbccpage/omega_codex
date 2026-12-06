# A009 - Repair namespaces, imports, and source anchors

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A003](A003_root_lean_builds.md), [A005](A005_deduplicate_mirrors.md)
- **Authority effect:** `None`

## Target statement

Replace stale paths and names with stable theorem identifiers and verified anchors.

## Invariant

Every paper citation resolves to an existing declaration in the rooted canonical module.

## Boundary

Line numbers are advisory; stable declaration names and source hashes are authoritative.

## Witness

All cited PO-000 and PO-001 declarations resolve under their actual namespaces.

## Falsifier

A stale L001 namespace, missing module stem, or nonexistent omega_engine Lean path fails the
link audit.

## Current evidence

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:831,1223
- lean4/research_programs/004_projection_obstruction/po001_core.lean

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

A resolved name is not evidence that the theorem says what the prose claims.
