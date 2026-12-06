# J003 - Quarantine false and definition-as-derivation shells

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A003](A003_root_lean_builds.md), [A006](A006_theorem_status_taxonomy.md)
- **Authority effect:** `None`

## Target statement

Move or label quarantined sources, record reasons, and add forbidden-evidence tests.

## Invariant

False, inconsistent, vacuous, or field-projection-only modules cannot appear in theorem
evidence or build roots for the endpoint.

## Boundary

Quarantine preserves provenance but removes authority and claim mappings.

## Witness

The observer-relative singleton no-equivalence theorem is rejected because the singleton
structures are equivalent.

## Falsifier

If any quarantined declaration reappears as a proof anchor, the claim audit fails.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J003_quarantine_false_shells.lean`

- lean4/research_programs/000_witnessed_difference/000_observer_relative_regimes.lean:51-81
- lean4/research_programs/000_witnessed_difference/classical_quantum_lift.lean:13-52
- lean4/research_programs/004_projection_obstruction/po000_beyond_paper_advancements.lean

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Preserving a historical source is not admitting its claims.
