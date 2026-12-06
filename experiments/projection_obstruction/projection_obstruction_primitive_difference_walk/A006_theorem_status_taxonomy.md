# A006 - Apply a theorem-status taxonomy

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A003](A003_root_lean_builds.md), [A004](A004_bind_axiom_receipts.md)
- **Authority effect:** `None`

## Target statement

Generate a claim-to-statement map with status and exact assumption boundary.

## Invariant

Every claim is classified as proved conditional, countermodel, imported definition, open
obligation, numerical replay, or quarantined.

## Boundary

The status is relative to the frozen source and explicit assumptions; it is not inferred
from names such as Core, audit, or theorem.

## Witness

The quotient universal property is marked proved conditional while Phi existence is marked
open.

## Falsifier

A numerical Python example or structure field labeled MECHANIZED fails the status audit.

## Current evidence

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction_claim_ledger.md
- lean4/shared_kernel/primitive_difference.lean

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Conditional consequences are not genesis derivations.
