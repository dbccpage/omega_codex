# A002 - Reconcile manifests with the files on disk

- **Evidence status:** `REPLAYED`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A001](A001_freeze_source_revisions.md)
- **Authority effect:** `None`

## Target statement

Define manifest scope explicitly and regenerate or split manifests until the set comparison
is exact.

## Invariant

Each manifest enumerates exactly the files it claims to govern, with no silent extras or
missing entries.

## Boundary

The witnessed-difference estate currently has 205 Lean files while its manifest claims 22;
projection obstruction has 24 Lean files while its manifest names nine.

## Witness

A validator reports an exact set equality between manifest entries and governed files.

## Falsifier

Adding an unlisted Lean file or listing a missing file makes the validator fail.

## Current evidence

Regenerated 2026-08-18. Each manifest is now the exact `.lean` set
under its `lean_home` at freeze `da93e272` (WD 205, PO 24). Old
`omega_engine/lean4/...` prefixes and the false WD count of 22 are gone.
Validator exact on both scopes. A match is not a build or a proof.

- lean4/research_programs/000_witnessed_difference/000_witnessed_difference_manifest.json
- lean4/research_programs/004_projection_obstruction/004_projection_obstruction_manifest.json

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

A manifest match does not imply that its files build or that their claims are correct.
