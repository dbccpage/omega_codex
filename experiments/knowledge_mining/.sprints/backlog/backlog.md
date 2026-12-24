# BACKLOG

## OBJECTIVES

### O1: Refactor ORM Base

| Item | Owner | Priority |
|------|-------|----------|
| **Refactor ORM Base**: Unify `backend.models.base` and `shared_kernel` to prevent metadata split. | Tech Lead | High |


### O2: Fix Conftest

| Item | Owner | Priority |
|------|-------|----------|
| **Fix Conftest**: Restore `conftest.py` to use `create_all` once ORM is fixed. | QA | Medium |


### O3: Audit Requirements

| Item | Owner | Priority |
|------|-------|----------|
| **Audit Requirements**: Ensure all dev dependencies (pytest, rich, etc.) are in `requirements-dev.txt`. | DevOps | Low |


### O4: Deploy Poller

| Item | Owner | Priority |
|------|-------|----------|
| **Deploy Poller**: Set up `sentinel_poller` as a systemd service or container. | DevOps | High |


# BACKLOG

## What Could Be Improved

1. **Database ORM Stability**: The codebase suffers from "Split Brain" regarding SQLAlchemy `Base` classes (`backend.models.base` vs `backend.domain.shared_kernel`). This caused significant friction in setting up the test environment (`InvalidForeignKey` errors).
2. **Schema Management**: `conftest.py` had to be heavily modified to support the test run, including manual `CREATE TABLE` statements. This is fragile and should be properly fixed in the codebase.
3. **Dependency Management**: Missing packages (`pytest`, `jinja2`) had to be installed ad-hoc. `requirements.txt` should be auditing.

---

## Action Items

| Item | Owner | Priority |
|------|-------|----------|
| **Refactor ORM Base**: Unify `backend.models.base` and `shared_kernel` to prevent metadata split. | Tech Lead | High |
| **Fix Conftest**: Restore `conftest.py` to use `create_all` once ORM is fixed. | QA | Medium |
| **Audit Requirements**: Ensure all dev dependencies (pytest, rich, etc.) are in `requirements-dev.txt`. | DevOps | Low |
| **Deploy Poller**: Set up `sentinel_poller` as a systemd service or container. | DevOps | High |

## Possible Stories

### [STORY-102-001] Council Architecture Definitions

**Description**: Define the top-level orchestrators and chairs.

- [x] Create `cc-chair.md` (Level 1)
- [x] Create `procurator-uc.md` (Level 2)
- [x] Create `procurator-sadc.md` (Level 2)
- [x] Create `blackrod.md` (Enforcer)
**Status**: COMPLETE (Verified in `/.claude/agents/`)
**Points**: 3

### [STORY-102-002] Domain Agent Definitions

**Description**: Define the specialized Level 3 domain councils.

- [x] Create `panepistimion.md` (The University)
- [x] Create `aletheia.md` (Truth)
- [x] Create `dianoia.md` (Immune System)
- [x] Create `thanatos.md` (Adversarial)
- [x] Create `erc.md` (Calibration)
- [x] Create `kybernesis.md` (Governance)
- [x] Create `ergon.md` (Work)
- [x] Create `glossa.md` (Language)
**Status**: COMPLETE (Verified in `/.claude/agents/`)
**Points**: 5

### [STORY-102-003] Core Cognitive Skills

**Description**: Implement the primary skills used by councils.

- [x] Create `epistemic-audit` skill
- [x] Create `magic-gap-measurement` skill
- [x] Create `narrative-denoising` skill
- [x] Create `pedagogical-scaffolding` skill (re-unified with pedagogy-improvement logic)
- [x] Create `presentation-monetizer` skill
**Status**: COMPLETE (Verified in `/.claude/skills/`)
**Points**: 5

### [STORY-102-004] Dual-Store Synchronization

**Description**: Initialize the `/.anomalon/` mirror for all agents and skills.

- [x] Create `/.anomalon/agents/`
- [x] Create `/.anomalon/skills/`
- [x] Sync initial definitions from `/.claude/`
**Status**: COMPLETE
**Points**: 2

### [STORY-102-005] Sprint Workflow Formalization

**Description**: Migrate architectural planning to formal SDLC sprint documents.

- [x] Create `.anomalon/sprints/102/kickoff.md`
- [x] Create `.anomalon/sprints/102/quality_gates.md`
- [x] Create `.anomalon/sprints/102/sprint_102_plan.md`
- [x] Migrate `01_RECURSIVE_ORCHESTRATION.md` etc. to `0_planning_documents/`
**Status**: COMPLETE
**Points**: 2

---

## Velocity & Capacity

- **Total Points**: 17
- **Actual Completed**: 17 (100%)
- **Status**: VERIFICATION SPRINT (Work was completed async and verified during planning)

## Risk Notes

- **MCP Server Blockage**: Direct DB updates currently blocked. Relying on file-based mirroring in `/.anomalon/`.
- **Latency**: High-dimensional Hilbert mapping skills are currently conceptual/script-based; full simulation requires Tier 2 compute.

---

## Sprint 151 — Workflow Reconstruction

**SAGA:** SAGA-005 Phase 2 (Diamond Hardening)
**Capacity:** 21 points
**Branch:** sprint-151
**Goal:** Total reconstruction and redesign of the Anomalon sprint workflow using the Perfect Rules Registry v2.0 and the 4E Embodiment Framework. Move all sprint skills from Goo to Crystallized.

| Story | Description | Points | Priority | Status |
|-------|-------------|--------|----------|--------|
| STORY-151-001 | Reconstruct Sprint-Planning Skill (Dual-Header) | 5 | P1 | TODO |
| STORY-151-002 | Reconstruct Sprint-Execution Skill (CrystallizationWatchdog) | 5 | P1 | TODO |
| STORY-151-003 | Reconstruct Sprint-Review Skill (Inspector Role) | 3 | P1 | TODO |
| STORY-151-004 | Reconstruct Sprint-Retrospective Skill (Automated Gates) | 5 | P1 | TODO |
| STORY-151-005 | Write Witness Document (WORKFLOW_REBORN) | 3 | P2 | TODO |

**Key Deliverables:**
- All 4 sprint workflow skills comply with Rule 009 Dual-Header Protocol
- CrystallizationWatchdog wired into planning, execution, and retrospective
- OmegaAssigner wired into planning, execution, and review
- Batch Signal Extraction and Web Edit Detection as mandatory retrospective gates
- Witness document recording the full Goo-to-Crystallized lineage
- Crystallization Score target: >= 0.80

---
> *The plan is a map of the territory we have already conquered in the mind.*
