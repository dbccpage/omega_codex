# J007 - Enforce the source-to-claim bijection

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A006](A006_theorem_status_taxonomy.md), [A008](A008_repair_claim_identifiers.md), [A009](A009_repair_namespaces_anchors.md)
- **Authority effect:** `None`

## Target statement

Generate and validate the bijection report after ledger repair.

## Invariant

Every public claim maps to one exact theorem, conditional proof schema, numerical artifact,
or OPEN row, and every admitted theorem has a claim disposition.

## Boundary

Many-to-one helper mappings are allowed only when explicitly grouped; claim ID collisions
are forbidden.

## Witness

A generated report resolves each paper claim to a stable declaration and statement hash.

## Falsifier

An orphan claim, orphan theorem, stale line anchor, or duplicate ID fails CI.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J007_source_claim_bijection.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction_claim_ledger.md
- omega_research/programs/004_projection_obstruction/000_projection_obstruction/docs/claim_code_map.yaml

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Mapping a claim to code does not upgrade numerical code to proof.
