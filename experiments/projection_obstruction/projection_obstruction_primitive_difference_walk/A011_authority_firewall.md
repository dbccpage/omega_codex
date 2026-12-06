# A011 - Keep mathematical evidence outside promotion authority

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A004](A004_bind_axiom_receipts.md), [A010](A010_freeze_falsifier_suite.md)
- **Authority effect:** `None`

## Target statement

Document and test the no-authority boundary for all generated artifacts.

## Invariant

All roadmap objects, proofs, receipts, and model outputs have AuthorityEffect None.

## Boundary

Execution, publication, or promotion requires a separately governed human or system
decision.

## Witness

A valid exact-repair certificate remains inert until an external authorization step consumes
it.

## Falsifier

A caller-authored PASS, signature, theorem name, or replay receipt cannot mutate a registry
or execute a solver.

## Current evidence

- lean4/research_programs/000_witnessed_difference/core_l025_08_exact_repair_not_authority.lean
- lean4/research_programs/000_witnessed_difference/core_l025_15_route_output_not_certification.lean

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Higher coherence and formal proof organize evidence; they do not mint authority.
