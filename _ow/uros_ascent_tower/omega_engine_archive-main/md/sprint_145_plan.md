# Sprint 145 Plan

**Goal:** Close the Sovereign Inversion SAGA: Phase 3.5 (Human Log), Phase 4 (20 roles + meta_director), and SAGA archive in `.anomalon/sprints/141/saga/`. Establish full sprint workflow artifacts for process invariance.

**Type:** Feature / SAGA closure  
**Capacity:** 18 points  
**Branch:** sprint-145  
**Epic reference:** `.anomalon/sprints/143/EPIC_DOC_V002.md` § Execution Plan

---

## SAGA Phases (Full Arc)

All phases of the Sovereign Inversion SAGA, in execution order. Sprint 145 delivers the final phases and archives the SAGA; earlier phases were completed in prior sprints/PRs.

| Step | Phase | Status | Deliverables / Key paths |
|------|--------|--------|---------------------------|
| **1** | **Phase 0.5 — Foundation** | ✅ Done | Logging (structlog, Seq, no-print); mypy strict on `anomalon_kernel.infrastructure.*`; DB context. `anomalon_kernel/infrastructure/logging/configure.py`, `config_service.py`, `db/context.py`. |
| **2** | **Phase 1 — Migration** | ✅ Done | Gates and events moved to kernel; backend re-exports. `anomalon_kernel/gates/`, `anomalon_kernel/memory/sprint_events.py`, `pg_event_store.py`; `backend/engine_lib/gates/`, `backend/engine_lib/events/` re-export from kernel. |
| **3** | **Phase 2 — The Hierarchy (Coronation)** | ✅ Done | CosmicTier and tier adapters. `anomalon_kernel/invariant/cosmology.py` (CosmicTier); `backend/engines/inference/` (hella, behemoth, koroviev, azazello); `anomalon_kernel/engines/gateway/woland_gateway.py` (T5 → T6/T7). |
| **4** | **Phase 3 — The Memory** | ✅ Done | BlobStore (CAS); EventSpine ledger stores `blob_hash`; crystallize for T0 candidates. `anomalon_kernel/memory/blob_store.py`, `anomalon_kernel/agents_mcp/event_spine.py`, `anomalon_kernel/memory/crystallize.py`; migration `003_sentinel_observations_blob_hash`. |
| **5** | **Phase 3.5 — Human Log** | ✅ Done | Dual-write: BlobStore + `.anomalon/sprints/{S}/diamond_press/{actor}.md` (content included), `diamond_pattern.md`. `anomalon_kernel/memory/sprint_logger.py`. |
| **6** | **Phase 4 — Finish line** | ✅ Done | 20 roles in kernel; meta_director in backend. `anomalon_kernel/roles/grid.py` (GRID_ROLES, Role, get_roles_by_*); `backend/engines/orchestration/meta_director.py` (Input → Hella → [Grid] → Master). |

**SAGA closure:** When sprint-145 is merged to main, the SAGA is closed. Archive and next steps: `.anomalon/sprints/141/saga/README.md`.

---

## Stories

### [STORY-145-001] Phase 3.5 — Human Log (SprintLogger content in diamond_press)

**As a** developer  
**I want** per-actor diamond_press markdown to include full blob content  
**So that** the human log is self-contained without opening BlobStore files.

#### Acceptance Criteria
- [x] `anomalon_kernel/memory/sprint_logger.py` appends content to per-actor `.md` in a fenced block (e.g. ```text)
- [x] Ledger `diamond_pattern.md` and per-actor `{actor}.md` under `.anomalon/sprints/{S}/diamond_press/` are written on `SprintLogger.log()`
- [x] ACTIVE_SAGA updated to mark Phase 3.5 complete

#### Test Requirements
- [ ] Test type: unit
- [ ] Test file: tests/kernel/memory/test_sprint_logger.py (or existing memory tests)
- [ ] Coverage target: existing coverage maintained
- [ ] **Assertion quality criteria:** Assert rendered actor entry contains content snippet; no tautological assertions.

#### Estimate
- Points: 3
- Complexity: Low

---

### [STORY-145-002] Phase 4 — 20-Agent Grid (roles)

**As a** system  
**I want** 20 role definitions in the kernel  
**So that** Woland (meta_director) can cast actors by pillar and tier.

#### Acceptance Criteria
- [x] `anomalon_kernel/roles/grid.py` defines `Role` dataclass and `GRID_ROLES` (20 roles, 5 per pillar: monkey, jester, sentinel, cartographer)
- [x] `get_roles_by_pillar()` and `get_roles_by_tier()` helpers
- [x] `anomalon_kernel/roles/__init__.py` exports grid symbols

#### Test Requirements
- [ ] Test type: unit
- [ ] Test file: tests/kernel/roles/test_grid.py
- [ ] Coverage target: 100% for grid module
- [ ] **Assertion quality criteria:** Exact count 20 roles; pillar counts 5 each; tier assignments non-empty.

#### Estimate
- Points: 5
- Complexity: Medium

---

### [STORY-145-003] Phase 4 — Meta-Director (orchestration)

**As a** caller  
**I want** a single entry point that routes via Hella → [Grid] → Master  
**So that** the pipeline shape is documented and injectable.

#### Acceptance Criteria
- [x] `backend/engines/orchestration/meta_director.py` with `MetaDirectorInput`, `MetaDirectorOutput`, `meta_director_run(input_payload, router=..., assembler=...)`
- [x] Default behavior: route_tier T2, first 5 grid roles, passthrough assembled if no assembler
- [x] `backend/engines/orchestration/__init__.py` exports public API

#### Test Requirements
- [ ] Test type: unit
- [ ] Test file: tests/engines/orchestration/test_meta_director.py
- [ ] Coverage target: 90%+
- [ ] **Assertion quality criteria:** Output.assembled equals input.prompt when no assembler; grid_role_ids length 5; success True.

#### Estimate
- Points: 5
- Complexity: Medium

---

### [STORY-145-004] SAGA archive in 141/saga

**As a** team  
**I want** all SAGA-related documents in `.anomalon/sprints/141/saga/`  
**So that** the SAGA is archivable and “after merge” steps (sprint-planning 141, full workflow) are documented.

#### Acceptance Criteria
- [x] `.anomalon/sprints/141/saga/` contains README.md, ACTIVE_SAGA.md, SAGA_001.md, SAGA_002.md, RBG_TEAM_PROMPT.md, AGENT_PROMPTS.md
- [x] README states SAGA closed on merge of sprint-145 and references sprint-planning 141 + full workflow for invariance

#### Test Requirements
- [ ] Test type: N/A (documentation)
- [ ] Test file: N/A
- [ ] **Assertion quality criteria:** N/A

#### Estimate
- Points: 2
- Complexity: Low

---

### [STORY-145-005] Sprint workflow artifacts (plan, kickoff, quality_gates)

**As a** process  
**I want** sprint_145_plan.md, kickoff.md, quality_gates.md in `.anomalon/sprints/145/`  
**So that** sprint-review and retrospective can run for invariance.

#### Acceptance Criteria
- [x] `sprint_145_plan.md` (this file) with goal, stories, estimates
- [x] `kickoff.md` with date, goal, deliverables, DoD
- [x] `quality_gates.md` with code quality, security, review checklists

#### Test Requirements
- N/A (planning artifact)

#### Estimate
- Points: 3
- Complexity: Low

---

## Architecture Decisions

- **Phase 3.5:** Content included in actor markdown via `_render_actor_entry(..., content)` with ```text fence to avoid embedded backtick breakage.
- **Phase 4 roles:** Tier mapping follows EPIC_DOC_V002 (Monkey: Behemoth/Koroviev; Jester: Azazello/Behemoth; Sentinel: Hella/THE_PIT; Cartographer: Margarita).
- **meta_director:** No direct adapter calls in default path; router and assembler are optional injectors for future wiring.

## Timeline

- Planning: 2026-02-11
- Review: /sprint-review 145
- Execution: Already committed on sprint-145 (verification/formalization)
- Retrospective: /sprint-retrospective 145 after merge

## Inventory: Pre-existing folders and backlog (not in 145 scope)

The following were already present in `.anomalon/sprints/145/` and are **not** part of Sprint 145 delivered scope. They are deferred to **Sprint 145-0** (cleanup/tech debt).

### Pre-existing folders (141-scoped design artifacts)

| Folder | Contents | Note |
|--------|----------|------|
| **anomalon_red_team_expected/** | `sprints/141/design/red_team/examples/` — expected.* files per persona (woland, koroviev, behemoth, azazello, master, margarita, bezdomny, berlioz, pontius_pilate) | Project Woland Red Team test expectations; paths reference sprint 141. |
| **woland_codex_json/** | `sprint/141/Woland/codex/` — reasoning_kernel_codex.json, reasoning_kernel_encyclopedia.json, structural_lambda_codex.json, diamond_patterns.json, schemas/, README | JSON codex bundle; SHA-3 sealing; source-of-truth for kernel codex. |
| **woland_policy_registries/** | `sprint/141/Woland/policy/` — lambdas.manifest.json, meta_lambdas.yaml, genesis_additions.txt, README | Lambda & meta-lambda registries; seal in bedrock. |
| **saga/** | ACTIVE_SAGA, SAGA_001, SAGA_002, RBG_TEAM_PROMPT, AGENT_PROMPTS, README | Duplicate of canonical `.anomalon/sprints/141/saga/` (SAGA archive). |

### Backlog (backlog.md) — deferred to 145-0

- **O1: Clean up lambda-meta-kernel documents** — Source: `.anomalon/skills/lambda-engine/`. Convert kernel codex/encyclopedia/structural lambda codex to machine-readable JSON + schemas + SHA-3; diamond patterns; CI preflight for SHA mismatch; generate Markdown from JSON; patch red_team.yaml with lambda_bindings.ids/meta.
- **O2: Project Woland** — Design-only deliverables (red_team.yaml, retinue_test_matrix, woland_retinue.py.txt, agents_skills_lambda_map, sprint_plan, gaplist); persona→attack_vectors; Lambda/Meta registries sealed in bedrock; CI checks (manifest seal, reference hygiene, physics coverage, witness proofs). The folders above contain 141-scoped artifacts; wiring and canonical placement are unfinished.

**145-0:** All of the above is captured in `.anomalon/sprints/145-0/` as deferred work (backlog + disposition of 141 material in 145).

---

## Notes

- Sprints 136 and 137 have `review.md` but no `retrospective.md` (orphaned). Resolve before or after 145 per product owner.
- Sprint 145 work was implemented and pushed to sprint-145; this plan formalizes scope for review and retrospective.
