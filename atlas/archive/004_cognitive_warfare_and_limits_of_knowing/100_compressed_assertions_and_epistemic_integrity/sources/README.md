# Sources & Provenance Record (Papers 009–011)

- Review package provenance: [review_provenance.json](review_provenance.json)
- Baseline repositories pinned in `cogwar_codex_integration_review.md` (`sha256: 00e4fc08b02aac2ac180d9154efea01ed6fd913eb0e5d270685ba8b0d3c1d0b9`, `38457` bytes) and `source_manifest.json` (`sha256: 6d0525a88d0cbb489fc56efbec17c66065e53bffd8ff9a91aa952dc98850c103`, `8413` bytes):
  - `cognitive_warfare_and_institutional_and_actor_governance` review baseline `7968d138531b3a502fc8e7ff7589b4e720eb9b3b` (repository `HEAD` at start of Papers `009`–`011`: `314d97da9311c07e4325b477823a5f7d85983e3e`).
  - Sibling repository `omega_codex` review baseline `3cc9f8506745639cdca9cd4ab83eba1522485b3e` (local sibling `HEAD`: `33531f7eb06f688db347c9317b2142afc592b0d3`).
- Local finite witness verification script from the review bundle: `finite_epistemic_witnesses.py` (`sha256: 491870945905fc4a5a7cb5339a2b2edd55e394164865cff92fc331b2fe07d1a3`, `6184` bytes), whose enumerations and 8 structural witnesses are reproduced inside this repository by [epistemic_witnesses.py](../code/epistemic_witnesses.py) and recorded in [epistemic_witnesses.json](../receipts/epistemic_witnesses.json).

## Primary Referenced Codex Files (`omega_codex`)

Cited by path and commit (neither modified nor mirrored destructively inside this repository):

- `atlas/archive/codex/04_information.md` (`DER-153`, `DER-154`, `DER-160`)
- `atlas/archive/codex/05_presentation.md` (`DER-39`, `DER-44`, `DER-118`, `DER-600`, `DER-700`, `DER-701`, `TFQ-0701`)
- `atlas/archive/codex/10_the_ledger.md` (`DER-33`, `DER-56`, `DER-58`, `DER-123`, `DER-189`, `DER-190`, `DER-702`, `DER-703`, `TFQ-0684`)
- `fm/lean/Math/OmegaCodex/Presentation.lean` (`FinPresentation`, `SameOn`, `countTrue` lemmas)
- `fm/lean/Math/WitnessedDifference/FiberMinimaxAcceptor.lean` (`wholeFiber_sound`, `sound_iff_le_wholeFiber`, `verdict_ceiling`, `hitCount_eq_length`)

## Primary Referenced Cogwar Files

- [Paper 002: Institutions That Can Know](../../002_institutions_that_can_know/README.md) (sealed deposit; untouched)
- [Paper 004: Institutional knowledge and witnessed difference](../../004_institutional_knowledge_and_witnessed_difference/README.md) (audited snapshot; untouched)
- [Paper 005: Cognitive warfare and optimization](../../005_cognitive_warfare_and_optimization/README.md) and [case_contract.md](../../005_cognitive_warfare_and_optimization/case_contract.md) (audited snapshots; untouched)
- [Paper 006: Uncertainty to whom?](../../006_uncertainty_abstraction_and_observer_limits/README.md) (audited snapshot; untouched)
- [Longitudinal experiment documentation](../../../../documentation/experiments/longitudinal.md) and [witnessed_decisions/longitudinal.py](../../../../dag/derivations/publication_records/evidence/longitudinal-publication-source-20261101/witnessed_decisions/longitudinal.py)
- [WholeFiberAcceptance.lean](../../../../lean4/WholeFiberAcceptance.lean) and [Institution.lean](../../../../lean4/Institution.lean)
