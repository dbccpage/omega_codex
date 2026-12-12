---
name: techne-sprint-planning
description: "Guides sprint backlog grooming, capacity planning, ticket dependencies, and definition of done alignment."

operad_source_colours: ["State"]
operad_target_colour: "State"
operad_arity: 1
operad_residual: "unknown"
---

# `techne-sprint-planning`

**AuthorityEffect:** `None`.
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/` (template: `000_sprint_template/`).
**Shared Laws:** [sprint_gates.md](../_shared/sprint_gates.md#pre-sprint-discovery-gate).

## Trigger & Objective

Run when initiating or scoping a primary or cleanup (`N-0`) sprint. Produce an executable, test-specified plan backed by real discovery evidence before a single production line changes.

## Capacity & Alignment Rules

- **Target:** `<= 20` committed story points (`30` hard maximum). Split larger scopes into sequential sprints.
- **Goal Alignment:** The sprint goal must be reachable by completing all committed stories on branch `sprint-{NNN}`.
- **Cleanup Sprints (`N-0`):** Follow the exact same planning and review ceremony as primary sprints.

## Story Contract (Mandatory for Code Sprints)

Every code story in `sprint_{NNN}_plan.md` must declare:

1. Observable **Acceptance Criteria** including at least one failure/refusal path.
2. **Test Requirements** with:
   - `Test tier:` (`unit` | `integration` | `e2e`)
   - `Test file:` exact path (never `TBD`)
   - `Negative control:` concrete invalid/unauthorized/overflow case
   - `Mutation target:` predicate to break during execution to confirm tests bite
3. **Deploy / Migration Impact:** `None`, `Vercel`, `Render`, `Supabase RLS/migration`, or `CircleCI`.

## Planning Sequence

1. **Pre-Gate:** Verify sprint `{NNN}` is not already landed on `main` (`git log --oneline --grep="sprint-{NNN}"`). Create branch `sprint-{NNN}`.
2. **Preflight & Discovery Witness:** Follow [`preflight-checklist.md`](references/preflight-checklist.md) and populate `0_planning_documents/discovery.md` before first edit.
3. **Draft Core Artifacts:** Write `sprint_{NNN}_plan.md`, `kickoff.md`, and `quality_gates.md` (selecting one Sprint Type and dispositioning Vercel, Render, Supabase, and CircleCI). Detailed instructions: [`instructions.md`](references/instructions.md).
4. **Soviet Inspector Pre-Check:** Validate story test specs with `techne-code-soviet-inspector`.
5. **Executable Exit Gate (HARD BLOCK):**
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage planning
   ```
6. **Handoff:** Proceed to `/techne-sprint-planning-review {NNN}`.

## References

- [`instructions.md`](references/instructions.md) — step-by-step planning guide
- [`preflight-checklist.md`](references/preflight-checklist.md) — baseline checks, orphan & deferred audit
- [`async-work-tracking.md`](references/async-work-tracking.md) — handling pre-existing or verification work
- [`sprint-pivot-process.md`](references/sprint-pivot-process.md) — mid-sprint scope changes
- [`example-session.md`](references/example-session.md) — compact reference transcript
