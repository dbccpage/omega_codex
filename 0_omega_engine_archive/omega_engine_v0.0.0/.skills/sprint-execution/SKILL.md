---
name: sprint-execution
description: Kickoff the sprint_execution workflow. Scrum Master leads daily operations, Blackrod enforces quality. Use after /sprint-review approves. Triggers on "/sprint-execution", "start sprint", "begin sprint".
---

--- yaml
anomalon:
  category: sprint-workflow
  uros_mapping: UROS-3
  families: [sprint-workflow]
  status: Crystallized
  invariance_level: Tier 7
  codex_ref: .codex/skill/sprint-workflow/sprint-execution.codex
  lambda_id: LAMBDA-046
  sovereign_role: Analyst
  care_tradition: "Every story earns its DONE through evidence, not assertion."
  embodiment_anchor: "engine/substrate/anthropic_api"
---

# Sprint Execution Workflow

This skill initiates the **sprint_execution** workflow with Scrum Master leading and Blackrod enforcing.

## When to Activate

```
/sprint-execution          # Execute current sprint
/sprint-execution 014      # Execute sprint 014
```

## Prerequisites

- Sprint plan approved via `/sprint-review`
- Sprint folder exists with plan and quality gates

**Agent Source:** Primary agents live in `.anomalon/agents/` (~160 agents).
`.claude/agents/` is a secondary store (~29 agents, subset). When loading agent
prompts or referencing agent paths, `.anomalon/agents/` is the canonical source.

**Source:** Sprint 108 -- user correction (2026-02-05)

## Pre-Execution Gate (MANDATORY)

**CRITICAL - HARD BLOCK:** Before executing ANY sprint work, verify ALL planning documents exist.

### Plan Document vs Workflow Bypass

**CRITICAL:** A detailed sprint plan provided in conversation is INPUT to the planning workflow, NOT a bypass of it.

```
IF user provides a sprint plan document AND asks to "implement" or "execute":
  1. CHECK: Does .anomalon/sprints/{N}/review.md exist with approval?
  2. IF NO: HALT and run /sprint-planning {N} first
  3. THEN: Run /sprint-review {N} to get approval
  4. ONLY THEN: Proceed with /sprint-execution
```

**Wrong response:** "I'll implement this plan directly."
**Correct response:** "I'll run /sprint-planning to create the official artifacts first."

A plan document (even a very detailed one) is NOT a substitute for:

- Proper `sprint_{N}_plan.md` in the sprint folder
- `kickoff.md` with team assignments
- `quality_gates.md` with acceptance criteria
- `review.md` with PO/Blackrod approval

**Source:** Sprint 084 - attempted implementation before planning workflow

### Gate Check

```bash
# Check ALL required planning documents exist
SPRINT_DIR=".anomalon/sprints/{NNN}"
MISSING=""

test -f "$SPRINT_DIR/kickoff.md" || MISSING="$MISSING kickoff.md"
test -f "$SPRINT_DIR/quality_gates.md" || MISSING="$MISSING quality_gates.md"
test -f "$SPRINT_DIR/sprint_{NNN}_plan.md" || MISSING="$MISSING sprint_{NNN}_plan.md"
test -f "$SPRINT_DIR/review.md" || MISSING="$MISSING review.md"

# Check 0_planning_documents is not empty (Source: Sprint 087/087-0 audit)
if [ -d "$SPRINT_DIR/0_planning_documents" ]; then
  if ! find "$SPRINT_DIR/0_planning_documents" -mindepth 1 -maxdepth 1 -print -quit | grep -q .; then
    MISSING="$MISSING 0_planning_documents/(empty)"
  fi
fi

if [ -n "$MISSING" ]; then
  echo "HARD BLOCK: Missing:$MISSING"
  echo "ACTION: Run /sprint-planning first"
else
  echo "PASS - All planning documents exist"
fi
```

### Gate Logic

```
REQUIRED_DOCS = [
  "kickoff.md",
  "quality_gates.md",
  "sprint_{N}_plan.md",
  "review.md"
]

missing = []
FOR each doc in REQUIRED_DOCS:
  IF doc does NOT exist:
    missing.append(doc)

IF missing is NOT empty:
  STOP execution immediately
  OUTPUT: "❌ HARD BLOCK: Cannot proceed. Missing: {missing}"
  OUTPUT: "ACTION: Run /sprint-planning first"
  EXIT without executing any stories

IF review.md exists but status != APPROVED:
  STOP execution immediately
  OUTPUT: "❌ BLOCKED: Sprint {NNN} review not approved. Check review.md status."
  EXIT without executing any stories

IF all docs exist AND review.md status == APPROVED:
  PROCEED with execution
```

### Error Messages

| Condition | Message |
|-----------|---------|
| Missing any planning doc | `❌ HARD BLOCK: Cannot proceed. Missing: [list]. Run /sprint-planning first.` |
| No review.md | `❌ HARD BLOCK: Sprint {NNN} has no review.md. Run /sprint-review {NNN} first.` |
| Review not approved | `❌ BLOCKED: Sprint {NNN} review status is {status}. Cannot execute unapproved sprint.` |
| All gates pass | `✓ Pre-execution gate PASSED. All 4 planning documents verified. Proceeding with Sprint {NNN} execution.` |

### BLOB Readiness Check (SOFT GATE)

After planning documents pass, verify BLOB/commitment tools are reachable:

```
BLOB_READY = false

TRY: Call blob_health_check tool (no arguments needed)
  IF overall_status == "healthy": BLOB_READY = true
  IF overall_status == "unhealthy" or tool errors: BLOB_READY = false

IF BLOB_READY:
  OUTPUT: "BLOB tools available. Per-story commitment tracking enabled."
ELSE:
  OUTPUT: "WARNING: BLOB tools (submit_commitment/submit_outcome) are not available."
  OUTPUT: "Per-story BLOB tracking (Step 6) will be skipped this sprint."
  OUTPUT: "Run blob_health_check for diagnostics."
  LOG: Record in completion.md BLOB Tracking table as "Tools unavailable at sprint start"
```

**Important:** BLOB tools ARE registered in server.py. When they silently fail, the root cause is **always a DB connectivity issue**, not a tool registration or config problem.

**Diagnostic tool:** Use `blob_health_check` (MCP tool, no arguments) to get structured pass/fail diagnostics for each layer of the BLOB infrastructure.

**Troubleshooting sequence when BLOB tools fail:**

1. **Check PostgreSQL service:** `pg_isready -h localhost -p 5432` (or on Windows: check Services for `postgresql-x64-18`)
2. **Check sdlc database exists:** `psql -U postgres -c '\l' | grep sdlc`
3. **Verify MCP server port 3001:** The MCP server must be running for tool calls to reach the handler
4. **Run migrations if table missing:** `alembic -c alembic_sdlc.ini upgrade head`
5. **Run `blob_health_check`:** Returns structured JSON with pass/fail per check and actionable troubleshooting steps for each failure

**This is a WARNING, not a BLOCK.** Sprints can proceed without BLOB tools (e.g., prompt-only sprints, MCP server down). However, the warning ensures the gap is visible and documented rather than silently ignored.

**Source:** Sprint 112 Retrospective Action Item #2 (zero BLOB submissions due to tools being wired mid-sprint), Sprint 113-0 STORY-113-0-001

**NO EXCEPTIONS:** Do not proceed with "we'll document later" - this caused PPT failures in Sprints 062, 063.

**Source:** Sprint 058 Retrospective Action Item #1, PPT failures 2026-01-30

### Anti-Pattern: Vibe Coding

**CRITICAL:** Do not start implementing code changes before sprint planning is complete.

```
IF user requests a change or feature:
  DO NOT immediately start writing code
  FIRST: Ask "Should I create a sprint plan for this?"
  IF work is substantial (> 30 minutes):
    REQUIRE: /sprint-planning first
    THEN: /sprint-review for approval
    ONLY THEN: /sprint-execution
```

**Source:** Sprint 103-0 session - ooutwire correction: "Create sprint plans before we change anything. You have a vibe coder's mental illness."

### Governance Model (Sprint 104)

**Blackrod Role:** Auditor/Enforcer only, NOT orchestrator.

```
DO NOT: Have Blackrod orchestrate sprints
DO: Have Blackrod receive escalations only when thresholds break

Orchestration Chain:
1. Human → Request sprint
2. SADC Director → Receives workflow req
3. SADC Director → Assigns Orchestrator
4. Sprint Orchestrator → Executes steps
5. Blackrod → Escalations ONLY
```

**Source:** Sprint 103-0 session - ooutwire directive: "Blackrod should not orchestrate sprints. He can if asked, since he has god-level rights, but we need an orch team."

## Required Sprint Documents

**CRITICAL: All planning documents must exist BEFORE execution begins.**

### Stage: Planning (must exist before execution)

**Directories:**

- `0_planning_documents/`
- `1_issues/`

**Files:**

- `backlog.md` (optional - ooutwire input)
- `kickoff.md`
- `quality_gates.md`
- `sprint_0NN_plan.md`

### Stage: Review (must exist before execution)

**Files:**

- `review.md`

### Stage: Retrospective (created after execution)

**Files:**

- `completion.md`
- `retrospective.md`

---

**Rationale**: Sprint documents provide traceability, enable review, and ensure proper workflow. Implementation without documentation is unacceptable.

## Workflow Overview

Sprint execution is **event-driven**, not step-based:

| Event | Handler | Action |
|-------|---------|--------|
| Story started | developers_dev | Begin implementation |
| PR created | code_reviewer | Review code |
| PR merged | devops | CI/CD pipeline |
| Tests pass | qa_dev | Verify acceptance |
| Story done | scrum_master | Update burndown |

## Instructions

### Step 1: Load Agents

```python
# Lead
mcp__agents__get_agent_prompt(agent_name="scrum")

# Enforcer
mcp__agents__get_agent_prompt(agent_name="blackrod")
```

### Step 2: Submit BLOB1

Blackrod submits evaluation START for sprint execution.

**CRITICAL: UUID Format Required**

The `start_client_request_id` and `end_client_request_id` parameters MUST be valid UUIDs:

```python
import uuid

# WRONG - will fail with "invalid input syntax for type uuid"
start_client_request_id="028-0-completion-20260112"

# CORRECT - use uuid.uuid4()
start_client_request_id=str(uuid.uuid4())
```

### Step 3: Database Migration Check (MANDATORY)

Before any development begins, verify database schema is current:

```bash
# Check pending SDLC migrations
alembic -c alembic_sdlc.ini current
alembic -c alembic_sdlc.ini heads

# Check pending content migrations (if applicable)
alembic -c alembic_content.ini current

# Run pending migrations
alembic -c alembic_sdlc.ini upgrade head
```

**Verification Checklist**:

- [ ] All migrations applied (`current` matches `heads`)
- [ ] ORM models match database schema
- [ ] No migration errors in logs

**Rollback Procedure** (if migration fails):

```bash
# Rollback last migration
alembic -c alembic_sdlc.ini downgrade -1

# Or rollback to specific revision
alembic -c alembic_sdlc.ini downgrade <revision_id>
```

### Step 4: Branch Hygiene Verification (MANDATORY)

**CRITICAL:** Before executing ANY sprint work, verify the current branch matches the sprint.

```bash
# Get current branch
git branch --show-current

# Expected pattern: sprint-{NNN} or sprint-{NNN}-{suffix}
# Example: sprint-073, sprint-073-0
```

**Gate Logic:**

```
current_branch = git branch --show-current
expected_pattern = "sprint-{sprint_number}"

IF current_branch does NOT match expected_pattern:
  OUTPUT: "⚠️ WARNING: Current branch is '{current_branch}', expected 'sprint-{sprint_number}'."
  OUTPUT: "Consider: git checkout -b sprint-{sprint_number} OR git checkout sprint-{sprint_number}"
  ASK: "Proceed anyway? [y/n]"

IF current_branch matches expected_pattern:
  OUTPUT: "✓ Branch hygiene check PASSED. On branch '{current_branch}'."
```

**Verification Checklist:**

- [ ] Current branch matches `sprint-{N}` or `sprint-{N}-{suffix}` pattern
- [ ] Branch name matches sprint folder number
- [ ] No uncommitted changes from previous sprint

**Branch Creation Rule:** If starting a new sprint and no matching branch exists, create it BEFORE any work begins:

```bash
git checkout -b sprint-{NNN}
```

**Source:** Sprint 073 Retrospective Action Item #1 (branch mismatch incident); Sprint 074 incident - work done on sprint-058 branch caused "missing docs" confusion

### Step 5: Sprint Cancellation Authority (MANDATORY)

**HARD RULE:** Developer agents do NOT have authority to cancel sprints.

Sprint cancellation REQUIRES explicit approval from:

- **Blackrod** (orchestrator)
- **ooutwire** (product owner)

**Before cancelling ANY sprint:**

1. STOP and request approval in conversation
2. Document cancellation reason
3. Get explicit written approval from Blackrod or ooutwire
4. Only then proceed with cancellation

**What constitutes cancellation:**

- Creating retrospective.md with CANCELLED status
- Moving sprint to archive with CANCELLED status
- Deleting sprint artifacts
- Any action that terminates an approved sprint

**Gate Logic:**

```
IF story involves sprint cancellation:
  STOP execution immediately
  OUTPUT: "⚠️ AUTHORITY CHECK: Sprint cancellation requires Blackrod or ooutwire approval."
  OUTPUT: "Sprints to cancel: [list]"
  OUTPUT: "Reason: [reason]"
  ASK: "@blackrod or @ooutwire - Approve cancellation? [y/n]"

  IF approval NOT received:
    story.status = "BLOCKED"
    story.blocker = "Awaiting cancellation authority"
    DO NOT proceed with cancellation

  IF explicit approval received:
    PROCEED with cancellation
    DOCUMENT approver in retrospective.md
```

**Violation Response:**

- Immediate halt of cancellation
- Revert any cancellation artifacts created
- Report to Blackrod for review

**Source:** Sprint 068 - unauthorized cancellation attempt by developer agent

### Step 6: Per-Story BLOB Tracking (MANDATORY)

**CRITICAL:** Every story MUST submit BLOB-1 (predictions) at start and BLOB-2 (actuals) at completion. This is not optional -- it feeds the calibration system.

**Per-Story Protocol:**

```
FOR each story in sprint:
  1. BLOB-1: Submit predictions before starting work
     - p_success: estimated probability of completion
     - expected_duration_minutes: time estimate
     - expected_outputs: files/artifacts this story will produce

  2. EXECUTE: Do the work

  3. BLOB-2: Submit actuals after completion
     - actual: 1 (success) or 0 (failure)
     - outputs_produced: actual files created
     - duration_minutes: actual time spent
```

**Hard Gate Logic:**

```
FOR each story transitioning to IN_PROGRESS:
  IF BLOB-1 has NOT been submitted for this story:
    STOP: "BLOCKED: Story {STORY_ID} cannot start without BLOB-1 submission."
    DO NOT begin implementation work.

FOR each story transitioning to DONE:
  IF BLOB-2 has NOT been submitted for this story:
    STOP: "BLOCKED: Story {STORY_ID} cannot close without BLOB-2 submission."
    DO NOT mark as DONE.
    REVERT status to IN_PROGRESS.
```

**BLOB Tracking Table (MUST appear in completion.md):**

```markdown
## BLOB Tracking

| Story | BLOB-1 Submitted | BLOB-2 Submitted | p_success | actual |
|-------|-------------------|-------------------|-----------|--------|
| STORY-{N}-001 | YES/NO | YES/NO | 0.XX | 1/0 |
```

**Why mandatory:** Sprint 107 retrospective found that skipping per-story BLOB tracking means no calibration data is generated. Without BLOB-1/BLOB-2 per story, the Brier score system has nothing to calibrate against.

**Source:** Sprint 107 Retrospective Action Item #1, Sprint 108-0 STORY-108-0-001

### Step 7: Initialize Sprint Board

- Create/update sprint tracking
- Set story statuses to "TODO"
- Initialize burndown

### Step 8: Daily Operations

**Daily Standup (Scrum Master):**

- What was done yesterday?
- What's planned today?
- Any blockers?

**Blocker Destruction (Blackrod):**

- Identify blockers immediately
- Escalate or resolve
- Document resolution

### Step 9: Story Lifecycle

For each story:

```
TODO → IN_PROGRESS → CODE_REVIEW → TESTING → DONE
```

Each transition triggers:

1. Agent assignment (based on story type)
2. **BLOB-1 submission (MUST -- see Step 6 hard gate)**
3. Work execution
4. **BLOB-2 submission (MUST -- see Step 6 hard gate)**
5. Quality gate check

**Enforcement:** IF BLOB-1 was not submitted before work began, STOP and submit it before proceeding. IF BLOB-2 is missing at DONE transition, REVERT to IN_PROGRESS. See Step 6 for full gate logic.

### Step 10: Soviet Inspector During Implementation (MANDATORY)

**CRITICAL:** Run the Soviet Inspector **after writing tests for each story**, not just at pre-DONE gate time. Catching weak assertions early avoids rework.

**When to invoke:**

```
FOR each story:
  1. Write implementation code
  2. Write tests
  3. RUN SOVIET INSPECTOR on new test files   ← HERE (early catch)
  4. Fix any violations immediately
  5. Continue to pre-DONE gate (Step 11)      ← Final confirmation
```

**Command:**

```bash
# After writing tests for a story
python scripts/test_quality_inspector.py tests/test_<story_feature>.py

# Or run on all new test files
python scripts/test_quality_inspector.py tests/test_*.py --verbose
```

**Why during implementation (not just pre-DONE):** Sprint 107 review noted "re-audit at execution time" but the Soviet Inspector was never formally run during execution. The pre-DONE gate (Step 11) is a final safety net, but catching issues during implementation is cheaper.

**Source:** Sprint 107 Retrospective Action Item #3

### Step 11: Pre-DONE Quality Gate (MANDATORY - PER STORY - SOVIET INSPECTOR)

**CRITICAL:** BEFORE marking ANY story as DONE, run the Soviet Inspector on that story's test files.

```python
# Gate Logic - Execute for EACH story before DONE
for story in stories_to_mark_done:
    # Identify test files for this story
    test_files = story.test_file_paths  # From story's Test Requirements section

    if not test_files:
        story.status = "BLOCKED"
        story.blocker = "No test files specified in story"
        continue

    # Run Soviet Inspector on story's tests
    result = run_test_quality_inspector(test_files)

    if result.exit_code == 1:  # VETO
        story.status = "BLOCKED"
        story.blocker = f"Test quality VETO: {result.violations}"
        OUTPUT: f"STORY {story.id} BLOCKED by Soviet Inspector"
        OUTPUT: result.violations
        # DO NOT mark as DONE

    elif result.exit_code == 0:  # PASS
        story.status = "DONE"
        OUTPUT: f"STORY {story.id} test quality APPROVED"
```

#### Omega Truth Verification (Part of Pre-DONE Gate)

Before marking a story DONE, verify its Lambda kernel has a valid Omega truth value:

```python
from anomalon_kernel.engines.omega_assignment import OmegaAssigner

assigner = OmegaAssigner()
truth = assigner.assign_truth(story.lambda_id)

if truth.value == "false":
    story.status = "BLOCKED"
    story.blocker = f"Omega truth is FALSE for Lambda {story.lambda_id}"
    OUTPUT: f"STORY {story.id} BLOCKED: Lambda truth value is FALSE (test_pass_rate < 0.5)"
elif truth.value == "indeterminate":
    OUTPUT: f"WARNING: Lambda {story.lambda_id} truth is INDETERMINATE. More witnesses needed."
elif truth.value in ("true", "unknown"):
    OUTPUT: f"Omega truth OK for Lambda {story.lambda_id}: {truth.value} (confidence: {truth.confidence})"
```

**Source:** SAGA-004 Sprint 148 -- OmegaAssigner engine

**Command to Run:**

```bash
# For single story test file
python scripts/test_quality_inspector.py tests/test_story_feature.py

# For multiple test files
python scripts/test_quality_inspector.py tests/test_feature.py tests/test_integration.py
```

**VETO Conditions (Story remains BLOCKED):**

| Condition | Result |
|-----------|--------|
| Weak assertions found | BLOCKED - fix assertions |
| Missing downgrade test | BLOCKED - add downgrade test |
| No test file exists | BLOCKED - create tests first |
| Coverage below threshold | BLOCKED - add more tests |

**DONE Requirements (ALL must pass):**

- [ ] Test file(s) exist for the story
- [ ] Soviet Inspector returns exit code 0 (PASS)
- [ ] All acceptance criteria have corresponding assertions
- [ ] No weak assertion patterns detected
- [ ] **Witness Artifact:** Evidence path under `.anomalon/evidence/` exists (log, screenshot hash, or test report). No path = No credit; do not mark DONE without it.

**No story closes with weak tests or without an evidence path. Period.**

**Source:** Sprint Workflow Quality Enforcement (Soviet Inspector Model)

### Step 12: Quality Enforcement (Blackrod)

Before any merge:

- [ ] Tests pass (100%)
- [ ] **Test quality verified (no weak assertions)** - Run `/test-quality`
- [ ] Linter clean
- [ ] Security scan clean
- [ ] Code reviewed
- [ ] Acceptance criteria met

**Test Quality Gate (MANDATORY):**

Before marking ANY story DONE, run test quality scan:

```bash
# Check for weak assertions
grep -rn "assert.*>=\s*[01]" tests/ --include="*.py"
grep -rn "assert\s+True" tests/ --include="*.py"
```

If weak assertions found, story is BLOCKED until fixed.

### Step 13: Verification Before Completion (MANDATORY)

**Pattern adopted from:** obra/superpowers

Before marking ANY story as DONE, verify the fix actually works:

```
VERIFICATION_BEFORE_COMPLETION:
1. REPRODUCE: Can you trigger the original problem/need? (should fail before fix)
2. FIX: Apply the implementation
3. VERIFY: Does the same trigger now produce the expected result?
4. REGRESS: Run broader regression to ensure no breakage
5. DOCUMENT: Record what was verified and how
```

**Verification Checklist:**

| Step | Action | Must Pass |
|------|--------|-----------|
| 1 | Reproduce original state/problem | Y |
| 2 | Apply implementation | Y |
| 3 | Verify expected behavior | Y |
| 4 | Run related tests | Y |
| 5 | Manual spot-check if UI change | Y (if applicable) |

**Anti-pattern:** Marking DONE based on "code looks right" without verification.

**Source:** obra/superpowers verification-before-completion pattern (Sprint 069)

### Step 14: Sprint Completion

When all stories DONE:

1. Final quality gate check
2. Sprint metrics compiled
3. BLOB2 submitted
4. **Write completion.md** (MANDATORY -- see below)
5. Handoff to retrospective

### Step 14.5: CrystallizationWatchdog Sweep (MANDATORY)

**CRITICAL:** Before writing completion.md, run the CrystallizationWatchdog to scan for any Lambda candidates that matured during this sprint's execution.

```python
from anomalon_kernel.engines.crystallization_watchdog import CrystallizationWatchdog

watchdog = CrystallizationWatchdog()
result = watchdog.run_cycle()

# Record in completion.md
crystallization_report = {
    "scan_duration_ms": result.scan_duration_ms,
    "candidates_found": result.candidates_found,
    "lifts_attempted": result.lifts_attempted,
    "lifts_succeeded": result.lifts_succeeded,
    "lifts_failed": result.lifts_failed,
}
```

**Gate Logic:**

```
IF result.lifts_failed > 0:
  OUTPUT: "WARNING: {lifts_failed} crystallization lifts failed"
  OUTPUT: "Failed candidates will be retried in next sprint"
  # NOT a hard block — informational only during execution

IF result.lifts_succeeded > 0:
  OUTPUT: "CRYSTALLIZED: {lifts_succeeded} Lambda candidates promoted"
  # Record promoted Lambdas in completion.md Crystallization Report
```

**Crystallization Report Template (add to completion.md):**

```markdown
## Crystallization Report

| Metric | Value |
|--------|-------|
| Scan Duration | {scan_duration_ms}ms |
| Candidates Found | {candidates_found} |
| Lifts Attempted | {lifts_attempted} |
| Lifts Succeeded | {lifts_succeeded} |
| Lifts Failed | {lifts_failed} |

### Promoted Lambdas

| Lambda ID | Name | Previous Status | New Status |
|-----------|------|----------------|------------|
| LAMBDA-XXX | name | Mature | Crystallized |
```

**Source:** SAGA-004 Sprint 149 -- CrystallizationWatchdog engine

### Step 15: Write completion.md (MANDATORY -- BEFORE Retrospective)

**CRITICAL:** `completion.md` MUST be written as the final execution step, BEFORE `/sprint-retrospective` is invoked. The retrospective's pre-gate check requires this file.

**Review Constraint (Witness Artifact):** Before marking any story DONE, an **Evidence path** under `.anomalon/evidence/` must exist (log, screenshot hash file, or test report). No path = No credit; do not mark the story as DONE without a path.

**Template:**

```markdown
# Sprint {N} Completion

**Date:** YYYY-MM-DD
**Status:** COMPLETE
**Points Delivered:** X/Y (Z%)

## Story Completion

Evidence path required for DONE. No path = No credit. Path must be under `.anomalon/evidence/`.

| Story | Pts | Status | Evidence path (required for DONE) | Notes |
|-------|-----|--------|-----------------------------------|-------|
| STORY-{N}-001: ... | X | DONE | .anomalon/evidence/sprint-{N}/STORY-{N}-001_test_report.txt | ... |
...

## Exit Criteria Verification

| Criterion | Status | Evidence |
|-----------|--------|----------|
| ... | PASS/FAIL | ... |

## Quality Gates

| Gate | Status |
|------|--------|
| All tests pass | PASS/FAIL |
| ... | ... |
```

**Why mandatory:** Sprint 107's retrospective was blocked by the PPT gate because completion.md was missing -- it had to be written on-the-fly during the retrospective, which defeats the purpose of the gate.

**Source:** Sprint 107 Retrospective Action Item #4

### Step 16: Handoff

```
SPRINT_EXECUTION COMPLETE

Sprint {{SPRINT_NUMBER}} execution finished:
- Stories completed: X/Y
- Points delivered: Z
- Quality gates: PASSED

NEXT WORKFLOW: sprint_devops_review
REQUEST: Run /sprint-devops-review to conduct DevOps audit
```

## Event Handlers

| Event | Agent | Response |
|-------|-------|----------|
| `story.started` | developers_dev | Begin coding |
| `pr.created` | code_reviewer | Review PR |
| `pr.approved` | devops | Merge and deploy |
| `tests.passed` | qa_dev | Verify acceptance |
| `story.blocked` | blackrod | Destroy blocker |
| `quality.failed` | blackrod | Reject and escalate |

## Burndown Tracking

Track daily:

- Points remaining
- Stories in each state
- Blockers active
- Team velocity

## Agent Progress Monitoring

When using background agents (`run_in_background: true`) for long-running tasks:

### Checking Agent Status

```bash
# Use /tasks command to list all background tasks
/tasks

# Press Ctrl+T to toggle full task list view
# Press 't' to teleport into a running task
```

### Reading Agent Output

```python
# When agent runs in background, tool result includes output_file path
# Use Read tool to check progress:
Read(file_path=output_file_path)

# Or use Bash with tail for recent output:
tail -50 {output_file_path}
```

### Best Practices for Parallel Agents

1. **Launch agents in parallel** - Use single message with multiple Task tool calls
2. **Check status periodically** - Use TaskOutput with `block=false` for non-blocking check
3. **Wait for completion** - Use TaskOutput with `block=true` when ready to collect results
4. **Resume if needed** - Use `resume` parameter with agent ID from previous invocation

### Structured Progress Patterns

For complex multi-agent workflows:

- Agents write intermediate results to sprint scratchpad
- Use structured output format for status tracking
- Aggregate results from parallel agents using SubagentStop patterns

**Source:** Sprint 073-0 STORY-073-0-002 (Agent progress visibility improvement)

## UROS Tier Mapping

| Sprint Phase | UROS Tier | CODEX Lambda | Sovereign Role | 4E Mode |
|-------------|-----------|-------------|---------------|---------|
| Sprint Execution | Tier 7 | LAMBDA-046 | Analyst | Embodied |
| Story Lifecycle | Tier 7 | LAMBDA-046 | Analyst | Enacted |
| Quality Enforcement | Tier 11 | LAMBDA-129 | Inspector | Enacted |
| Pre-DONE Gate | Tier 14 | LAMBDA-151 | Analyst | Extended |
| Completion | Tier 15 | LAMBDA-170 | Inspector | Extended |

**Source:** anomalon_kernel/agents_mcp/workflow/domain/primitives.py -- WorkflowLambdaMapping

## Related Skills

| Skill | Relationship |
|-------|--------------|
| sprint-planning | Provides the plan this skill executes |
| sprint-review | Must pass before execution begins |
| sprint-devops-review | Next step: DevOps audit before retrospective |
| sprint-retrospective | Reviews execution outcomes after DevOps review |
| blackrod | Enforces quality during execution |
| run-tests | Validates code changes during execution |
| **test-quality** | MANDATORY: validates test assertions before story DONE |
| code-review | Reviews PRs created during execution |
| commit | Used for committing story implementations |

**Family:** sprint-workflow (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED, QUALITY_GATES

Summary:

- Must have sprint-review approval before starting (APPROVAL_REQUIRED)
- All quality gates must pass before story completion (QUALITY_GATES)
- Blockers must be escalated immediately to blackrod

## Next Workflow

After completion, run `/sprint-devops-review` to conduct the DevOps audit, then `/sprint-retrospective` for the retrospective.
