# Current source map: 018 Operating system

AuthorityEffect: None.
Review date: 2026-11-16.
This map is not a proof. The host refusal below is what an opened test file expects. The test was not re-run for this map.

## Read this first

- OEOS is the host package at `omega_engine_operating_system/`. It is user-space task hosting, not a machine kernel.
- A parsed request is not admission. The opened test expects ping JSON to be refused.
- The stage port is a module, `omega_engine_woland/domain/stage_ports.py`, not a `stage/` directory.
- Encrypted artifact custody is described in `omega_engine_operating_system/README.md` beside `infrastructure/encrypted_artifact_cas.py`.
- Education lessons are prose. This strand has no notebook and no spoken script file.

## Code

- `omega_engine_operating_system/domain/` includes `task.py`, `route.py`, `receipt.py`, `experience.py`, and `arena.py`. Package text says `arena.py` is solver admission, not an occurrence arena.
- `omega_engine_operating_system/application/task_service.py` and `application/ports.py` are present.
- `omega_engine_operating_system/infrastructure/` includes `encrypted_artifact_cas.py`, checkout leases, and SQLite stores.
- `omega_engine_operating_system/adapters/oeos_host.py` defines the host adapter. The 2026-11-16 review says the opened method refuses a request that was parsed and not admitted.
- `omega_engine_operating_system/adapters/oeop/cas.py` is the CAS module the lesson link targets.
- `omega_engine_operating_system/adapters/prompt_civ/event_log.py` names an `event_log.jsonl` path.
- `omega_engine_operating_system/entrypoints/` includes `cli.py`, `api.py`, and `daemon.py`.
- The code note is `omega_engine_product_planning_office/architecture_review/07_cognitive_operations_and_operating_system.md`.

## Tests

- `omega_engine_operating_system/tests/test_oeos_host_refuses_unchecked.py` expects code `HOST_REQUEST_REFUSED` for ping JSON and for non-JSON bytes.
- Nearby names include `test_runtime_typed_refusal.py`, `test_security_artifact_cas.py`, `test_oeos_entrypoints.py`, and `test_durable_event_log_concurrency.py`.
- This map does not say the suite passed.

## Prose

- Package prose: `omega_engine_operating_system/README.md`.
- Education hubs: `omega_engine_education/documentation/018_oeos/README.md` and `00_index.md`.
- Four concept lessons live in `018_oeos/curriculum/concepts/`.
- Design notes live in `018_oeos/_design_docs/`. There is no `_design_docs/` directory inside the package root.
- Eight JPEG files live in `018_oeos/_images/`. They are not video.

## What this does not show

- It does not show a directory `omega_engine_woland/stage/`.
- It does not show that the education path `_intelligence/oeos/cas/` and the package README path `_intelligence/_oeos/artifacts` are the same string.
- It does not show a Merkle type just because a lesson filename says Merkle.
- It does not show a recorded lesson.
- It does not show a fresh run of the host test.
