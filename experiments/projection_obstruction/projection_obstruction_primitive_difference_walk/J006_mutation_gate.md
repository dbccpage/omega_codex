# J006 - Mutation-test every load-bearing validator

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A010](A010_freeze_falsifier_suite.md), [J005](J005_cross_mirror_golden_fixtures.md)
- **Authority effect:** `None`

## Target statement

Build a mutation manifest and achieve kill coverage for every named gate.

## Invariant

Removing any theorem checker, boundary check, provenance binding, or countermodel assertion
makes at least one test fail.

## Boundary

Mutations are scoped to deterministic validators; model graders cannot substitute for exact
gates.

## Witness

Disable the p-fiber congruence check and observe the E018 fixture become a failing false
green.

## Falsifier

A test suite that remains green after a load-bearing check is removed is insufficient.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J006_mutation_gate.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

High line coverage alone is not semantic coverage.
