# Sprint 138-0 Backlog

**Source:** Sprint 138 Retrospective action items and tech debt.  
**Goal:** Close cleanup items so nothing is left to oblivion. Planning will also include agents/skills work (see separate planning doc created in this folder).

---

## Cleanup Work (from Sprint 138 Retro)

### 1. Lint fix and remove unused pytest

- **Priority:** P1
- **Owner:** developers_dev
- **Source:** Retro Action #1 / DevOps finding (Ruff)

Run `python scripts/local_ci.py --fix` and address any remaining Ruff on Sprint 138 files. Remove unused `pytest` import from `tests/test_verification_worker.py`.

**Acceptance:** Ruff clean on `tests/test_verification_worker.py` and any other Sprint 138–touched files.

---

### 2. Fix test_diamond_press weak assertion

- **Priority:** P1
- **Owner:** developers_dev
- **Source:** Retro Action #2 / Soviet Inspector VETO

In `tests/test_diamond_press.py`, fix weak assertion: `len(call_args_list) >= 1` → `== 1` (or equivalent strong assertion) where applicable.

**Acceptance:** `python scripts/test_quality_inspector.py tests/` passes (no VETO for this file).

---

### 3. Document or resolve DB revision mismatch

- **Priority:** P2
- **Owner:** database_sme
- **Source:** Retro Action #3 / DevOps finding (DB current)

Document when/why `130_admit_with_hold` appears in DB history vs migration tree, or add migration path for envs that have it.

**Acceptance:** Runbook or README note on alembic_sdlc revision alignment, or resolution so `alembic -c alembic_sdlc.ini current` succeeds in target env.

---

### 4. Commit Sprint 138 and open PR

- **Priority:** P1
- **Owner:** developers_dev
- **Source:** Retro Action #4 / DevOps (deployment readiness)

Commit all Sprint 138 artifacts and code on branch `sprint-138`. Open PR (sprint-138 → main) per `/github` skill.

**Acceptance:** All Sprint 138 deliverables committed; PR created and linked in sprint folder or completion.

---

### 5. Document verification worker startup

- **Priority:** P2
- **Owner:** devops_dev
- **Source:** Retro Action #5 / DevOps recommendation

Add to runbooks or README: how to start the verification worker (e.g. `python -m backend.sentinel.verification_worker`), env vars, and that migration must be at head first.

**Acceptance:** One place in repo (runbook or README) documents worker startup and prerequisites.

---

## Planning Inputs

- **Agents and skills:** A separate planning document (to be created in this folder) will define agents/skills work for this sprint. Run the provided prompt to generate that doc, then run `/sprint-planning 138-0`.
