# A001 - Freeze source revisions and corpus hashes

- **Evidence status:** `REPLAYED`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** None.
- **Authority effect:** `None`

## Target statement

Create the source inventory and record anomalonpy and external Fable commit identifiers.

## Invariant

Every theorem and endpoint-paper claim is evaluated against one immutable source revision
and byte inventory covering the Lean estates and canonical PO-000 package.

## Boundary

A Git commit and SHA-256 inventory establish provenance only; neither establishes truth or
successful elaboration.

## Witness

Recomputing the inventory at the frozen commit produces the same 324 file hashes.

## Falsifier

Changing one source byte or reviewing an unpinned worktree must change or invalidate the
inventory.

## Current evidence

Freeze is anomalonpy commit `da93e27267d01ffdb52ab299d3b9bf41b2eba201`.
Fable pin is 19L57G1 commit `de080af8511f35bfe0ce3075270be62a7fb8ce5b`.
Replayed 2026-08-18: 324 of 324 listed hashes match at that freeze.
Current anomalonpy HEAD no longer has the inventory file — that is the
intended fail if you look at the wrong commit.
Lean does not hash the 324 files itself. That is left unbound on purpose.

- lean4/research_programs/000_witnessed_difference
- lean4/research_programs/004_projection_obstruction
- omega_research/programs/004_projection_obstruction/000_projection_obstruction

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

The inventory does not promote Fable PR20 candidate claims or validate duplicated mirrors.
