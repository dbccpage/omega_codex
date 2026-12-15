# Sprint 137 Plan

**Sprint:** 137
**Date:** 2026-02-08
**Goal:** The Kinetic Shift (Flow & Manifestation) — first physics lesson + DB migration + opponent-processing verification.

---

## Stories

### STORY-137-001: The "Axiom of Persistence" DB Migration (4 pts)

**Description:** Physically move workflow_runs, workflow_instances, and workflow_steps from the sdlc database to the orchestration database. Harden PostgresContext to support a secondary connection for orchestration. No more "dropping things"; Cartographer must report Congruence Score 1.0 for the move.

**Acceptance criteria:**

- [ ] workflow_runs, workflow_instances, workflow_steps live in orchestration DB
- [ ] PostgresContext (or equivalent) supports secondary connection for orchestration
- [ ] Cartographer congruence score 1.0 for the move
- [ ] No data loss; tests pass

---

### STORY-137-002: Pilot Physics Lesson "The Noether Invariant" (5 pts)

**Description:** Generate a 5-minute educational module on Noether's Theorem. Loop: Monkey drafts script + image prompts → Jester attacks physics logic and image prompts → Gemini images → ElevenLabs narration. Output: .mp4 or folder with lesson, images, audio.

**Acceptance criteria:**

- [ ] Monkey produces draft; Jester prunes; pipeline completes
- [ ] At least one synthesized lesson artifact (video or folder)
- [ ] Physics logic and prompts pass Jester gate

---

### STORY-137-003: The "Silence Protocol" and Safe Deserialization (3 pts)

**Description:** Enforce [LOGGING] and [INTEGRITY] globally. Replace raw json.loads() in kernel with Pydantic models. Apply @ΛΩ marker to EducationEngine so intermediate vibe-code chatter doesn't pollute output.

**Acceptance criteria:**

- [ ] No raw json.loads() in kernel; Pydantic used for deserialization
- [ ] EducationEngine marked; intermediate chatter controlled
- [ ] Tests updated

---

### STORY-137-004: News Engine Seed (1 pt)

**Description:** Scale scraper_engine to first 1000-URL cluster for raw material for next week's lessons.

**Acceptance criteria:**

- [ ] Scraper hits 1000-URL cluster; data available for downstream

---

## Dependencies

| Story | Depends on |
|-------|------------|
| 137-002 | 137-001 (orchestration available for workflow state) optional |
| 137-003 | None |
| 137-004 | None |

---

## Opponent processing & stress tests

- **Stress test 001** (calculus limits): `python scripts/run_stress_test.py 001` — verifies Monkey/Jester/Sentinel tracking.
- **MCP/DB cleanup:** Review other developer's MCP server and database movement; add tests so every step is Monkey/Jester/Cartographer-observable. See `0_planning/opponent_processing_testing.md`.

---

## Notes

- Sprint 137 folder was created; this plan aligns with existing backlog.md.
- Full sprint planning cycle (kickoff → review → execution → retro) should be run once to validate the process.
