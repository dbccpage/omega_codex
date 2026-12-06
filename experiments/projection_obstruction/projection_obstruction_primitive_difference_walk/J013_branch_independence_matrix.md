# J013 - Enforce branch-independent builds

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [F014](F014_payload_curvature_lggr.md), [G029](G029_certificate_to_isphi1_binding.md), [H022](H022_no_mori_zwanzig_identification.md), [I027](I027_quantum_branch_independence.md)
- **Authority effect:** `None`

## Target statement

Generate and enforce an import-dependency matrix.

## Invariant

Set-theoretic, cochain, replica, observer, differential, and quantum branches each build
without importing sibling branches except through named bridge modules.

## Boundary

Shared foundations are listed; accidental circular support is forbidden.

## Witness

Cold-build each branch root in isolation.

## Falsifier

Removing one sibling directory must not invalidate an independent branch.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J013_branch_independence.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:76-80,923-958,1163-1168

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Branch independence does not preclude later explicit comparison theorems.
