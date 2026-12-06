# J002 - Remove reverse dependencies from foundational kernels

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A003](A003_root_lean_builds.md), [C012](C012_cochain_dualization.md), [D003](D003_cochain_to_primitive_difference.md)
- **Authority effect:** `None`

## Target statement

Split core definitions from downstream classification and application files.

## Invariant

Primitive and finite-cochain definitions compile without importing downstream classifiers,
governance packets, or application programs.

## Boundary

Downstream applications may import the kernel, never the reverse.

## Witness

A dependency graph places primitive relation, quotient, cells, and cochains before Phi/Gamma
classifiers.

## Falsifier

Introducing an LG006 or runtime import into the foundational module fails the architecture
gate.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J002_reverse_dependency.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Import cleanliness does not itself prove the mathematics.
