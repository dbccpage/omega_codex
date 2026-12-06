# A013 - Transport the reviewed Fable frontier without importing overclaims

- **Evidence status:** `OPEN`
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A001](A001_freeze_source_revisions.md), [A006](A006_theorem_status_taxonomy.md), [A012](A012_publishable_claim_ceiling.md)
- **Authority effect:** `None`

## Target statement

Create a theorem-transport table with statement hashes, assumptions, countermodels, and
accepted/rejected claim wording.

## Invariant

Every Fable theorem used by this roadmap is mapped by stable name and exact statement to one
local obligation, with external commit provenance.

## Boundary

The external 19L57G1 frontier is evidence input, not an imported build dependency; PR20
candidate statements remain untrusted until repaired and merged.

## Witness

Map Fable PrimDiff first to B013-B016, then map functional witnessed kernels to B004-B010;
map graph and boundary results only to the priced imports in Phase C.

## Falsifier

The PR20 pair-choice theorem exhibits one valid and one invalid pair, not two compatible
kernels or a no-canonical-selector theorem; its hard-coded gate examples do not prove
four-way independence.

## Current evidence

- external
  19L57G1@CBCEE0918981467D48A3D28C0AA21ED1B0607A65/lean4/Derivation/ContactKernel.lean
  SHA-256 0254915B95D764EFA4232EC517570ABDF4F7667C029019033644A4A8494DC21F
- external
  19L57G1@CBCEE0918981467D48A3D28C0AA21ED1B0607A65/lean4/Derivation/PrimitivePassage.lean
  SHA-256 3CF23FAC380E5E31D76944045285B6285AA9AFB38504B885D429447EF05A764E

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

A theorem name, PR note, clean check, or large theorem count does not enlarge its statement.
