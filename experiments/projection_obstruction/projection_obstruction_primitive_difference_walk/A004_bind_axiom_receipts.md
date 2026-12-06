# A004 - Bind theorem statements to axiom receipts

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A003](A003_root_lean_builds.md)
- **Authority effect:** `None`

## Target statement

Replace free-standing Print axioms shells with a generated, independently checked receipt
bundle.

## Invariant

A receipt identifies theorem name, normalized statement hash, source hash, environment, and
exact axioms reported by Lean.

## Boundary

A signature or content hash establishes issuer or byte identity, not semantic soundness.

## Witness

Replaying the audit against the frozen build reproduces every theorem statement and axiom
set.

## Falsifier

Changing a theorem statement, import, source, or toolchain invalidates the receipt.

## Current evidence

- lean4/research_programs/000_witnessed_difference/wave1_axiom_audit.lean
- lean4/research_programs/004_projection_obstruction/po000_axiom_audit.lean

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

A receipt cannot turn a false theorem in an inconsistent imported environment into
trustworthy mathematics.
