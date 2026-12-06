# A008 - Repair claim identifiers and formulas

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A001](A001_freeze_source_revisions.md), [A006](A006_theorem_status_taxonomy.md)
- **Authority effect:** `None`

## Target statement

Repair the YAML and Markdown ledgers and add schema/cross-reference tests.

## Invariant

Every claim ID is unique and its formula matches the paper and theorem statement.

## Boundary

Observer IDs and short-time IDs must not share accidental labels; formula normalization must
preserve constants.

## Witness

H1 through H7 exist exactly once and E5 matches the paper's quadratic density bound without
the spurious division by two.

## Falsifier

Deleting H4, shifting H IDs, or reusing D1 through D4 for unrelated Python claims fails
validation.

## Current evidence

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction_claim_ledger.yaml
- omega_research/programs/004_projection_obstruction/000_projection_obstruction/docs/claim_code_map.yaml

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

A corrected identifier does not upgrade the evidence status of its claim.
