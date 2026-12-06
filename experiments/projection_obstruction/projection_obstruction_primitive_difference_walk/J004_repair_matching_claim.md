# J004 - Repair the overnamed matching bound

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A006](A006_theorem_status_taxonomy.md)
- **Authority effect:** `None`

## Target statement

Either formalize the combinatorial theorem or rename and downgrade the current helper.

## Invariant

Any matching-size lower bound names a matching, graph, maximum-degree hypothesis, and proves
the claimed cardinal inequality.

## Boundary

The existing Nat division lemma with an unused degree hypothesis is only arithmetic.

## Witness

A finite graph and an explicitly constructed maximal or greedy matching.

## Falsifier

A theorem with no matching object cannot support a matching-size claim.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J004_repair_matching_claim.lean`

- lean4/research_programs/004_projection_obstruction/po004_matching_skeleton.lean:16-19

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

This matching branch is not needed for the set-theoretic descent spine.
