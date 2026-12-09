# Current source map: 008 Operads

> **Canonical Consolidation Pointer:** The single canonical documentation hub for Moscow and Woland swarm operads is [`../moscow/operads/README.md`](../moscow/operads/README.md) (source reconciliation in [`../moscow/operads/00_source_map_and_reconciliation.md`](../moscow/operads/00_source_map_and_reconciliation.md)). This source map remains preserved in place.

AuthorityEffect: None.
Review date: 2026-11-16.
This page is a map of source on disk. It is not a general theory of operads and not a learner outcome.

## Read this first

- The live package is `omega_engine_operads/`. There is no top-level `operads/` directory.
- `skill_operad/` lives inside that package, not inside `omega_engine_operations/`.
- The 2026-11-16 review describes a ten-colour planar slot substitution for skills and workflows. It does not describe a symmetric operad textbook.
- That review reports a live signature of 237 operations and 10 identities, and an empty composition table in `composition_matrix.json`. This page did not re-count those rows.
- Education pages that still say OEWAS are historical names for this strand.

## Code

- `omega_engine_operads/domain/operad/` and `domain/pfp_operad/` are present, with capability, executor, and instruction-admission modules beside them.
- `omega_engine_operads/skill_operad/` is present.
- Also on disk: `application/`, `catalog/`, `contracts/`, `controllers/`, `infrastructure/`, `registry/`, `rules/`, `workflows/`, and `governance/`.
- `omega_engine_operads/ffi.py` is present.
- The architecture note is `omega_engine_product_planning_office/architecture_review/03_operads.md`.

## Tests

- `omega_engine_operads/tests/` is present. This map does not say the suite passed.
- A registry command printed in the education README is a historical note from 2026-10-22. It is not a result from this date.

## Prose

- Hub: `omega_engine_education/documentation/008_oeop/README.md` and `00_index.md`.
- Neighbors: `atlas/`, `levels/`, `curriculum/`, `normal_forms/`, `lean4/`, `code/`.
- The README links `014_normal_forms` and `product_planning_office/plans/...`. Those education and planning paths are not in this checkout.
- Images under `_images/` are figures, not video.

## What this does not show

- It does not show that an empty composition table is a checked associativity law.
- It does not show that a skill markdown file is an admitted operation.
- It does not show a restored OEWAS epic under a product-planning office.
- It does not show audio or video for this strand.
- It does not show a fresh run of the operad type registry.
