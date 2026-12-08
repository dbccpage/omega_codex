# Current source map: 019 Operations

AuthorityEffect: None.
Review date: 2026-11-16.
This map is not a proof. Stored JSON under `evidence/` and `receipts/` is historical material until a page names the run that wrote it.

## Read this first

- The operations package root is `omega_engine_operations/`.
- Fallible results used by the host adapter come from `omega_engine_operations/domain/rop/result.py`.
- Local CI entry names on disk include `frontend/cli/local_ci_cli.py` and `entrypoints/local_ci.py`.
- There is no `omega_engine_operations/skill_operad/` directory. Operad code is `omega_engine_operads/`.
- There is no `omega_engine_operations/cicd_verification_suite/` directory.

## Code

- `omega_engine_operations/domain/cicd/` holds gate models and `gate_catalog_v3.yaml`.
- `omega_engine_operations/domain/rop/` holds `result.py` and related ok, err, and refusal modules.
- `omega_engine_operations/domain/claim_hygiene/`, `domain/packaging/`, and `domain/release/` are present.
- `omega_engine_operations/use_cases/cicd/`, `use_cases/packaging/`, `use_cases/claim_hygiene/`, and `use_cases/verification/evidence_freshness.py` are present.
- `omega_engine_operations/infrastructure/cicd/` includes local CI runtime code.
- `omega_engine_operations/controllers/` and `frontend/cli/` are present. CLI modules include `local_ci_cli.py`, `claim_hygiene_cli.py`, and `rc_receipt_cli.py`.
- `evidence/` and `receipts/` exist as stored trees. They were not minted for this page.

## Tests

- `omega_engine_operations/tests/` includes `cicd/`, `packaging/`, `unit/`, `verification/`, and `e2e/`.
- The education hub names `py -3.12 -m omega_engine_operations.frontend.cli.local_ci_cli`. This map does not say that command was run.
- A directory listing is not a green suite.

## Prose

- Education hubs: `omega_engine_education/documentation/019_oeops/README.md` and `00_index.md`.
- Concept lessons on disk are `lesson_01_core_engine_subsystems_and_topology.md`, `lesson_03_railway_oriented_result_handling.md`, and `lesson_04_discrete_state_invariants_and_auditability.md`. There is no lesson 02 file.
- `_design_docs/omega_engine_components.md` is a long catalog. The 2026-11-02 state report said most broken local links sat there. This page did not re-count them.
- `.github/workflows/` exists at the repository root. The hub's sentence that operations has zero GitHub Actions reliance does not mention that directory. The workflow files were not opened for this map.

## What this does not show

- It does not show `skill_operad/` inside this package.
- It does not show `omega_engine_providers/`.
- It does not show a product-planning-office README.
- It does not show audio, video, captions, or a notebook for this strand.
- It does not show a fresh local CI run.
