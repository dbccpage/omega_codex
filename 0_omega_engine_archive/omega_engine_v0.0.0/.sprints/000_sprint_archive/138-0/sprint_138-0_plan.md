# Sprint 138-0: Cleanup Sprint

**Source:** Sprint 138 Retrospective Action Items  
**Goal:** Close all action items and tech debt from Sprint 138 so nothing is left to oblivion.  
**Branch:** sprint-138-0 (from sprint-138 or main per convention)

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-138-0-001: Lint fix and remove unused pytest | 1 | P1 | developers_dev | Retro Action #1 |
| STORY-138-0-002: Fix test_diamond_press weak assertion | 1 | P1 | developers_dev | Retro Action #2 |
| STORY-138-0-003: Document or resolve DB revision mismatch | 1 | P2 | database_sme | Retro Action #3 |
| STORY-138-0-004: Commit Sprint 138 and open PR | 2 | P1 | developers_dev | Retro Action #4 |
| STORY-138-0-005: Document verification worker startup | 1 | P2 | devops_dev | Retro Action #5 |

**Total:** 6 points

---

## Story Details

### STORY-138-0-001: Lint fix and remove unused pytest

**Source:** Sprint 138 Retrospective Action #1 / DevOps finding (Ruff)

- Run `python scripts/local_ci.py --fix` and address any remaining Ruff on Sprint 138 files.
- Remove unused `pytest` import from `tests/test_verification_worker.py`.
- Acceptance: Ruff clean on `tests/test_verification_worker.py` and any other Sprint 138–touched files.

---

### STORY-138-0-002: Fix test_diamond_press weak assertion

**Source:** Sprint 138 Retrospective Action #2 / Soviet Inspector VETO

- In `tests/test_diamond_press.py`, ensure weak assertion is fixed: `len(call_args_list) >= 1` → `== 1` (or equivalent strong assertion) where applicable.
- Acceptance: `python scripts/test_quality_inspector.py tests/` passes (no VETO for this file).

---

### STORY-138-0-003: Document or resolve DB revision mismatch

**Source:** Sprint 138 Retrospective Action #3 / DevOps finding (DB current)

- Document when/why `130_admit_with_hold` appears in DB history vs migration tree, or add migration path for envs that have it.
- Acceptance: Runbook or README note on alembic_sdlc revision alignment, or resolution so `alembic -c alembic_sdlc.ini current` succeeds in target env.

---

### STORY-138-0-004: Commit Sprint 138 and open PR

**Source:** Sprint 138 Retrospective Action #4 / DevOps (deployment readiness)

- Commit all Sprint 138 artifacts and code on branch `sprint-138`.
- Open PR (e.g. sprint-138 → main) per `/github` skill.
- Acceptance: All Sprint 138 deliverables committed; PR created and linked in sprint folder or completion.

---

### STORY-138-0-005: Document verification worker startup

**Source:** Sprint 138 Retrospective Action #5 / DevOps recommendation

- Add to runbooks or README: how to start the verification worker (e.g. `python -m backend.sentinel.verification_worker`), env vars, and that migration must be at head first.
- Acceptance: One place in repo (runbook or README) documents worker startup and prerequisites.

---

## Definition of Done (138-0)

- All five stories completed and verified.
- No Sprint 138 action item or tracked tech debt from retro left open without a story or explicit deferral in backlog.

---

## Next Steps

Run the full cleanup workflow:

1. `/sprint-planning 138-0` (if further planning docs needed)
2. `/sprint-review 138-0`
3. `/sprint-execution 138-0`
4. `/sprint-devops-review 138-0`
5. `/sprint-retrospective 138-0`

Then proceed to `/sprint-planning 139` when ready.
