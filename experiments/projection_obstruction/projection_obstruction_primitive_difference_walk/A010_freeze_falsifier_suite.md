# A010 - Freeze finite falsifiers as first-class artifacts

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A004](A004_bind_axiom_receipts.md), [A006](A006_theorem_status_taxonomy.md)
- **Authority effect:** `None`

## Target statement

Create canonical fixtures for descent, orientation, exactness, weight, and projection
nonconflation failures.

## Invariant

Every claimed implication is paired with a smallest known model that fails when a
load-bearing hypothesis is removed.

## Boundary

Finite countermodels refute universal claims but do not prove positive general theorems.

## Witness

The Bool and Bool × Bool models replay identically across Lean and a deterministic mirror.

## Falsifier

Weakening a validator so an advertised false implication passes makes a mutation test fail.

## Current evidence

- lean4/shared_kernel/primitive_difference.lean:265-295,740-755
- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:533-563

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Countermodels do not select a preferred repair.
