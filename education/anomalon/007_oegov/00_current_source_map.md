# Current source map: 013 Governance

AuthorityEffect: None.
Review date: 2026-11-16.
This map is not a proof. It is a top-level directory map plus a few opened files. It does not read the `_law/` corpus.

## Read this first

- Education lessons are not a meeting and not a decision.
- The package on disk is `omega_engine_governance/`.
- Council deliberation code is under `omega_engine_governance/domain/council_deliberation/`.
- Authority labels in code include `omega_engine_governance/contracts/authority_effect.py` and `contracts/no_authority.py`.
- Planning-office epic links from older education sentences do not resolve. The epic register that does exist is `omega_engine_ppo/plans/epics/oegov/README.md`.

## Code

- `omega_engine_governance/_law/` has six strata: `00_constitution`, `10_math`, `20_execution`, `30_evidence`, `40_packets`, and `50_os`. A 2026-11-16 file count found 8453 files in `_law` and 4218 yaml/python pairs. This map does not read them.
- `omega_engine_governance/anomalon_councils/` includes `cognitive_warfare_gate.py`.
- `omega_engine_governance/contracts/` includes checkers and yaml corpora. `contracts/validate.py` records recognized files as not operationally validated when the operational validator is not wired. That is the review's reading of the source, not a test run.
- `omega_engine_governance/domain/` also includes `blackrod_enforcement/`, `swarm_control/`, `change_control/`, `evidence_custody/`, and `policy_compliance/`.
- `omega_engine_governance/use_cases/`, `infrastructure/`, and `frontend/` are present.
- The code review is `omega_engine_product_planning_office/architecture_review/06_governance.md`. Its grade for this package is C+.

## Tests

- `omega_engine_governance/tests/` includes `unit/`, `integration/`, `contexts/`, and `cognitive_warfare/`.
- Presence in the listing is not a pass.

## Prose

- Education hubs: `omega_engine_education/documentation/013_oegov/README.md` and `00_index.md`.
- Curriculum tracks `1100`, `1110`, and `1150` are lessons.
- The prior architecture index is `omega_engine_ppo/architecture_review/19_review_toc_and_grade.md`, with active reports under `review_2026_11_02`.
- Storyboards are text. They are not video.

## What this does not show

- It does not show `omega_engine_product_planning_office/plans/epics/oegov/`.
- It does not show the migration manifest cited by older education text.
- It does not show that a council id in yaml is an operational body.
- It does not show that a contract file is a legal finding or a mathematical result.
- It does not show a fresh test run.
