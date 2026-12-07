# Current source map: 009 Epistemic immune system

AuthorityEffect: None.
Review date: 2026-11-16.
This page is a map of source on disk. It is not biological immunity, not a safety proof, and not a learner outcome.

## Read this first

- The live package is `omega_engine_epistemic_immune_system/`.
- Paths named `eis/domain/` and `engine/crates_rs/core_epistemic_immune_system/` are not in this checkout.
- Pharmacy bytes used by the package code are `omega_engine_epistemic_immune_system/antibodies/pharmacy_catalog.json`. The loader also knows `_ic/cdc/antibodies/pharmacy_catalog.json`.
- Thymus screening is `domain/thymus.py`. This map does not edit it and does not weaken it.
- A candidate is not an admission. AuthorityEffect stays None.

## Code

- `domain/` includes `thymus.py`, `pharmacy_catalog.py`, `pharmacy_models.py`, `provisional_promotion.py`, `external_admission.py`, `guard_activation.py`, `danger_gate.py`, `clonal_selection.py`, `anergy.py`, and `failure_classes.py`.
- `use_cases/` includes `antibody_admission.py`, `provisional_promotion.py`, `guard_activation.py`, and `pharmacy_search.py`.
- `antibodies/` and `antiskills/` are present.
- Prompt-side caller feedback that talks to this boundary also lives in `omega_engine_pfp/workflows/families/caller_feedback.py` and `immunity.py`.
- The 2026-11-16 review is `omega_engine_product_planning_office/architecture_review/04_eis_and_prompt_civilization.md`. It reports that three correlated repetitions stay candidate on the support graph it opened, and that a seeder path can write `provisional` when `self_panel` is empty. Read that note before treating every promotion as a thymus result.

## Tests

- `omega_engine_epistemic_immune_system/tests/` is present. This map does not say the suite passed.

## Prose

- Hub: `omega_engine_education/documentation/009_oeeis/README.md` and `00_index.md`.
- Levels `levels/level_00` through `levels/level_10` are lessons. Some of them put a strong verb in a "narrowest claim" slot. Prefer the code map on this page when they disagree.
- `oeeis_notes.md` and `oeeis_anti_skills_and_mutation_gaps.md` are strand notes.
- `claim_status: verified` on the hub frontmatter is older than this package path. Treat it as a stale stamp.

## What this does not show

- It does not show that a detector is safe because it has a biological metaphor.
- It does not show that a pharmacy row is admitted.
- It does not show the missing product-planning epic named in the hub frontmatter.
- It does not show audio or video for this strand.
- It does not show a fresh test run.
