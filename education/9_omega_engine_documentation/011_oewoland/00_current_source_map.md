# Current source map: 011 Woland

AuthorityEffect: None.
Review date: 2026-11-16.
This map is not a proof. It records directories and files listed or opened on this date. It is not a test run.

## Read this first

- A retinue name is a strategy label. It is not a person who can admit, execute, or publish.
- The bout code that is on disk starts in `omega_engine_woland/use_cases/`, not in a `stage/` folder.
- The stage port module is `omega_engine_woland/domain/stage_ports.py`.
- Provider code listed here lives under `omega_engine_woland/infrastructure/providers/`.
- Education pages in `omega_engine_education/documentation/011_oewoland/` are prose. Two notebooks have one code cell each.

## Code

- `omega_engine_woland/domain/` holds models, ports, `stage_ports.py`, `stage_contracts.py`, provider types, and research records.
- `omega_engine_woland/use_cases/base_swarm/woland_swarm.py` defines `OmegaEngineWolandSwarm`.
- `omega_engine_woland/use_cases/teamwork.py` is the teamwork coordinator the hub names.
- `omega_engine_woland/use_cases/bout_service.py`, `act_helpers.py`, and `multi_round_critique_service.py` are present.
- `omega_engine_woland/entrypoints/cli.py` and `entrypoints/teamwork_cli.py` are present.
- `omega_engine_woland/infrastructure/providers/` holds provider adapters, including `llm_gateway.py`.
- `omega_engine_woland/controllers/`, `profile/`, `render/`, `runtime.py`, and `replay.py` are present.
- `omega_engine_woland/the_master_and_margarita/` holds yaml and markdown for personas and gates. Treat it as data and prose.
- `.agents/skills/woland`, `woland-claim-audit`, `woland-digests`, `woland-hermetic-task-audit`, and `woland-scope-falsifier` exist as skill folders. A folder is not a passing test.

## Tests

- `omega_engine_woland/tests/` is a large tree. This map does not say which tests passed.
- The education index names teamwork tests against commit `201dc8d` on 2026-10-15. Those sentences are historical notes. They are not today's results.

## Prose

- `omega_engine_education/documentation/011_oewoland/README.md` and `00_index.md` are the hubs.
- Numbered education files `01` through `14` are specifications. Read each page's own status before treating it as the current code.
- `omega_engine_woland/documentation/` holds separate notes such as `live_cli.md` and `shared_teamwork.md`.
- Curriculum storyboards are text plans. They are not audio and not video.

## What this does not show

- It does not show a directory named `omega_engine_woland/stage/`.
- It does not show that a four-file bundle and a five-file bundle are the same contract.
- It does not show a fresh pytest run or a public HTTP endpoint.
- It does not show that a persona or a skill markdown file admits a change.
- It does not show learner comprehension.
