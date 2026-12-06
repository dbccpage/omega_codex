# A007 - Create a dependency-priced assumption ledger

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A006](A006_theorem_status_taxonomy.md)
- **Authority effect:** `None`

## Target statement

Produce an import ledger referenced by every step and paper theorem.

## Invariant

Every carrier, function, relation, finiteness cut, order, coefficient system, norm,
topology, and physical structure appears at the node where it is first imported.

## Boundary

Logical primitives supplied by Lean are distinguished from domain-specific imported
structure.

## Witness

The graph branch explicitly imports cells and incidence; the quantum branch explicitly
imports complex Hilbert data and dynamics.

## Falsifier

Any theorem signature using an unledgered structure fails the dependency audit.

## Current evidence

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:76-80,923-958,1163-1168
- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:13-21

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

An imported object is not described as forced, native, or canonical without a separate
characterization theorem.
