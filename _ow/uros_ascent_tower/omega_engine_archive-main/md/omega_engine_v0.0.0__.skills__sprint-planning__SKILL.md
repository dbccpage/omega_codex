---
name: sprint-planning
description: Kickoff the sprint_planning workflow with Blackrod as orchestrator. Use when starting a new sprint, planning sprint scope, or when ooutwire says "start sprint X". Triggers on "/sprint-planning", "start sprint", "plan sprint".
---

--- yaml
anomalon:
  category: sprint-workflow
  uros_mapping: UROS-3
  families: [sprint-workflow]
  status: Crystallized
  invariance_level: Tier 15
  codex_ref: .codex/skill/sprint-workflow/sprint-planning.codex
  lambda_id: LAMBDA-161
  sovereign_role: Analyst
  care_tradition: "Every artifact deserves provenance; no work is invisible."
  embodiment_anchor: "engine/substrate/anthropic_api"
---

# Sprint Planning Workflow Kickoff

This skill initiates the **sprint_planning** workflow with Blackrod as orchestrator.

## When to Activate

```
/sprint-planning           # Auto-detect sprint from branch (sprint-XXX)
/sprint-planning 014       # Explicitly specify sprint 014
```

## Cleanup Sprint Workflow (MANDATORY)

**CRITICAL:** Cleanup sprints (N-0 pattern) require the FULL sprint workflow.

Do NOT skip planning or review for cleanup sprints. The workflow is:

```
/sprint-planning {N}-0 → /sprint-review {N}-0 → /sprint-execution {N}-0 → /sprint-retrospective {N}-0
```

**Why:** Cleanup sprints address technical debt and retrospective action items.
They deserve the same rigor as primary sprints to ensure quality.

**Source:** Sprint 061-0 - explicit correction about secondary sprint workflow

## Pre-Planning Gate: Already Committed?

Before starting sprint planning, check if the sprint was already executed:

```bash
git log --oneline --grep="sprint-{NNN}" -- | head -5
```

If a commit exists with `feat(sprint-{NNN}):` or `fix(sprint-{NNN}):`, the sprint
was already implemented. Do NOT re-plan. Instead:
- If completion.md missing: write it from the commit contents
- If retrospective.md missing: write it from commit + sprint artifacts
- If both exist: sprint is fully closed

**Source:** Sprint 113-0 session -- full planning/review ran for already-committed sprint

## Crystallization Gate (MANDATORY)

**CRITICAL:** Before finalizing the sprint plan, run the CrystallizationWatchdog scan to identify any Lambda candidates ready for lifting.

### Gate Logic

```python
from anomalon_kernel.engines.crystallization_watchdog import CrystallizationWatchdog

watchdog = CrystallizationWatchdog()
scan_result = watchdog.run_cycle()

if scan_result.candidates_found > 0:
    OUTPUT: f"CRYSTALLIZATION: {scan_result.candidates_found} candidates found"
    OUTPUT: f"Lifts attempted: {scan_result.lifts_attempted}"
    OUTPUT: f"Lifts succeeded: {scan_result.lifts_succeeded}"
    # Add crystallization stories to sprint backlog if lifts are available
    for candidate in scan_result.lift_candidates:
        if candidate.status in ("mature", "crystalline"):
            add_story(f"STORY-{N}-CRYST-{candidate.lambda_id}: Lift {candidate.name}")
```

### CrystallizationWatchdog Integration

| Phase | Action | Gate |
|-------|--------|------|
| Pre-Planning | Scan for mature Lambda candidates | SOFT (informational) |
| Story Creation | Add crystallization stories to backlog | If candidates found |
| Quality Gates | Verify lifted code passes AST + compilation | HARD (block if fail) |

**Source:** SAGA-004 Sprint 149 — CrystallizationWatchdog engine

## Omega Truth Assignment Gate (MANDATORY)

Before finalizing sprint planning, run the OmegaAssigner to compute truth values for all Lambda kernels touched by this sprint's stories.

### Gate Logic

```python
from anomalon_kernel.engines.omega_assignment import OmegaAssigner

assigner = OmegaAssigner()
for story in sprint_stories:
    if story.lambda_id:
        truth = assigner.assign_truth(story.lambda_id)
        story.omega_truth = truth
        if truth.value == "false":
            story.status = "BLOCKED"
            story.blocker = f"Lambda {story.lambda_id} has truth value FALSE (test_pass_rate < 0.5)"
        elif truth.value == "unknown":
            OUTPUT: f"WARNING: Lambda {story.lambda_id} has no witnesses. First-time work."
```

**Source:** SAGA-004 Sprint 148 — OmegaAssigner engine

## Workflow Overview

Single pipeline (no ghost participants). Profunctor: Backlog Item → Parsed Plan.

| Input | Output (hard-coded) |
|-------|---------------------|
| Backlog Item (goal, backlog/roadmap, capacity) | `sprint_{N}_plan.md`, `kickoff.md`, `quality_gates.md` in `.anomalon/sprints/{N}/` |

## Sprint Capacity Rules

- **Minimum:** 10 points
- **Standard:** 11-20 points
- **High:** 21-30 points
- **Over 30:** Requires ooutwire + sadc_director approval

## Cleanup Sprint Nomenclature

For tech debt cleanup sprints, use `-0` suffix (e.g., Sprint 105-0):

| Aspect | Regular Sprint | Cleanup Sprint |
|--------|----------------|----------------|
| Naming | Sprint N | Sprint N-0 |
| Type | Feature | Tech Debt Cleanup |
| Points | 30-35 typical | 20-25 typical |
| Source | Product backlog | Retrospective action items, tech debt |

**Cleanup sprint triggers:**

- 3+ deferred items from previous retrospectives
- Accumulated tech debt flagged in retros
- Multiple action items blocking future work

**Source:** Sprint 105-0 - established pattern for consolidating tech debt from Sprints 104 and 105

## Phantom Sprint Anti-Pattern

A **phantom sprint** is a sprint that completes planning and review but is never executed. The sprint artifacts exist (plan, review, kickoff) but no code is written and no retrospective is created.

**Consequences:**

- Out-of-order sprint execution (later sprints run before earlier ones)
- Code ownership confusion when multiple sprints share a branch
- Shared branches accumulate unrelated work across sprint boundaries
- Retrospective action items are never addressed

**Prevention:**

- Execute sprints in the order they are planned
- If a sprint must be deferred, formally cancel it: create a cancellation retrospective, archive the sprint folder, and extract unfinished work to the backlog
- Never plan a new sprint while an approved sprint awaits execution (see Orphaned Sprint Audit)
- **One branch per sprint (HARD RULE)** -- do not reuse a branch across sprint boundaries. When starting a new sprint, create a fresh branch from `main` after merging the previous sprint's PR. Branch name MUST match sprint number (`sprint-{NNN}`).

**Anti-pattern (Sprint 118):** The `sprint-113` branch accumulated work from sprints 116, 117, and 118, causing commit attribution confusion (Sprint 118 code committed under `feat(sprint-116):` label) and phantom sprint detection failures.

**Detection:** The Orphaned Sprint Audit (pre-flight checklist) catches phantom sprints by looking for sprints with `review.md` but no `retrospective.md`.

**Source:** Sprint 114 incident -- Sprint 115 was planned/reviewed but never executed; work was done on a shared branch with Sprint 114. Sprint 118 retrospective -- code committed under wrong sprint label due to shared branch accumulation.

## Sprint Goal/Scope Alignment (MANDATORY)

**CRITICAL:** The sprint goal MUST be achievable by completing all planned stories.

### Rule

If the sprint goal promises "100% X", then stories must cover 100% of X.

### Example

**Bad alignment:**

- Sprint goal: "100% Related Skills adoption across all 40 skills"
- Stories: Only cover 5 families (18 skills)
- Result: Goal claims 100%, but only 79% achievable

**Good alignment:**

- Sprint goal: "Related Skills adoption for planned skill families"
- Stories: Cover 5 families (18 skills)
- Result: Goal matches actual scope

### Verification Checklist

Before finalizing the sprint plan:

- [ ] Sprint goal uses measurable language
- [ ] Aggregate story scope matches goal scope
- [ ] Any items outside story scope are noted as "out of scope"
- [ ] Quality gates are achievable by planned stories

**Source:** Sprint 060 Retrospective - goal/scope mismatch lesson

## Required Sprint Documents

### Stage: Planning (this skill creates)

**Directories:**

- `0_planning_documents/`
- `1_issues/`

**Files:**

- `backlog.md` (optional - ooutwire input)
- `kickoff.md`
- `quality_gates.md`
- `sprint_0NN_plan.md`

### Stage: Review (sprint-review creates)

**Files:**

- `review.md`

### Stage: Retrospective (sprint-retrospective creates)

**Files:**

- `completion.md`
- `retrospective.md`

---

## Pre-Execution Gate (MANDATORY)

**CRITICAL:** No skills, code, or artifacts may be promoted to `.claude/skills/` or
merged without completing the sprint workflow:

1. `/sprint-planning` → Creates plan, kickoff, quality_gates
2. `/sprint-review` → Gets approval from Product Owner
3. `/sprint-execution` → Implements approved stories
4. `/sprint-retrospective` → Captures learnings

**Violation Response:**

- HALT all commits
- Rollback uncommitted changes
- Complete proper workflow from current step

**Source:** Sprint 069 - skills copied before planning (Blackrod enforcement)

---

## Pre-Flight Checklist (MANDATORY)

Before starting sprint planning, verify all external dependencies are available.

### Deferred Work Audit

Before planning a new sprint, check for features that have been deferred multiple times:

```bash
# Search for "deferred" or "postponed" in recent sprint retrospectives
grep -ri "defer\|postpone" .anomalon/sprints/*/retrospective.md | tail -10
```

If a feature has been deferred 3+ sprints, escalate to Product Owner for re-prioritization decision. Chronic deferral indicates either:

- Feature is not actually needed (descope it)
- Feature is blocked by something unstated (identify and plan for blocker)
- Feature keeps losing priority contests (needs executive decision)

**Source:** Sprint 074 - Content/Education engines deferred for 10 sprints without escalation

### Database Services Check

```python
# Check PostgreSQL (required for all sprints)
import socket
s = socket.socket()
s.settimeout(2)
pg_available = s.connect_ex(('localhost', 5432)) == 0
s.close()
print(f"PostgreSQL: {'AVAILABLE' if pg_available else 'NOT AVAILABLE'}")

# Check Neo4j (required for Graphiti memory stories)
s = socket.socket()
s.settimeout(2)
neo4j_available = s.connect_ex(('localhost', 7687)) == 0
s.close()
print(f"Neo4j: {'AVAILABLE' if neo4j_available else 'NOT AVAILABLE'}")
```

### Alembic Availability Check

```bash
# Check alembic is in PATH
py -3.12 -m alembic --version
```

### Pre-Flight Verification Checklist

| Check | Required | Command |
|-------|----------|---------|
| PostgreSQL port 5432 | Always | `socket.connect_ex(('localhost', 5432))` |
| Neo4j port 7687 | If Graphiti stories | `socket.connect_ex(('localhost', 7687))` |
| Alembic module | If migration stories | `py -3.12 -m alembic --version` |
| Git branch | Always | `git branch --show-current` |
| Clean working tree | Recommended | `git status --short` |
| npm install | If frontend stories | `cd frontend && npm install 2>&1` |
| Vitest available | If frontend tests | `cd frontend && npx vitest --version 2>&1` |

### Handling Failures

If pre-flight checks fail:

1. **PostgreSQL not available:**
   - Start PostgreSQL service
   - Or mark DB-dependent stories as BLOCKED in sprint plan
   - Document in `quality_gates.md`

2. **Neo4j not available:**
   - Start Neo4j service (if Graphiti stories planned)
   - Or defer Graphiti stories to future sprint

3. **Alembic not available:**
   - Run `pip install alembic` or use `py -3.12 -m alembic`
   - Document Windows setup if needed

4. **npm install fails (EBUSY or Rollup binary error):**
   - **Windows-only:** If you see a Rollup binary error, install the Windows binary as an **optional** dependency, for example: `npm install --save-optional @rollup/rollup-win32-x64-msvc`
   - Respect any existing `.npmrc` settings for optional dependencies; do **not** add the Windows-only Rollup package as a mandatory dependency for all platforms
   - Clean install (run the variant appropriate for your shell):
     - **POSIX shells (macOS/Linux/Git Bash):** `rm -rf node_modules package-lock.json && npm install`
     - **Windows CMD:** `rmdir /s /q node_modules && del /q package-lock.json && npm install`
     - **Windows PowerShell:** `Remove-Item -Recurse -Force node_modules, package-lock.json; npm install`
   - Close all `node.exe` processes before retry
   - Mark frontend stories as BLOCKED if unresolvable
   - See `frontend/docs/troubleshooting.md` for detailed solutions

5. **Vitest not available:**
   - Run `npm install` first
   - **Windows-only Rollup binary error:** install `@rollup/rollup-win32-x64-msvc` as an **optional** dependency (or follow repo-specific frontend Rollup guidance) rather than a mandatory cross-platform dependency
   - Verify with `npx vitest --version`

**Source:** Sprint 052 Retrospective Action #1 (STORY-052-0-001), Sprint 086-0 (npm EBUSY fix)

### Orphaned Sprint Audit (MANDATORY)

Before planning ANY new sprint, check for orphaned sprints:

```bash
# Find sprints with review.md (approved) but no retrospective.md
for dir in .anomalon/sprints/[0-9]*/; do
  if [[ -f "$dir/review.md" ]] && [[ ! -f "$dir/retrospective.md" ]]; then
    echo "ORPHAN: $dir"
  fi
done
```

**Gate Logic:**

```
IF orphaned sprints found:
  OUTPUT: "⚠️ ORPHANED SPRINTS DETECTED"
  FOR each orphan:
    OUTPUT: "Sprint {N}: approved but not executed"
  ASK: "Resolve orphans before planning? [y/cancel/defer to backlog]"
```

**Resolution Options:**

1. **Execute orphan** - Run `/sprint-execution {N}` for the orphaned sprint
2. **Cancel orphan** - Create cancellation retrospective.md, archive sprint
3. **Defer to backlog** - Extract incomplete work to next sprint's backlog.md

**Why mandatory:** Sprint 100 session discovered 4 orphaned sprints (068, 078, 082, 084) that were approved but never executed, with no retrospectives. This caused frustration and required extensive cleanup.

**Source:** Sprint 100 autoskill - orphaned sprint audit learning

---

## Instructions

When this skill is invoked:

### Step 1: Determine Sprint Number

```python
# From argument
sprint_number = args[0] if args else None

# Or from branch name (sprint-XXX)
if not sprint_number:
    branch = git_current_branch()
    if branch.startswith("sprint-"):
        sprint_number = branch.split("-")[1]
```

**IMPORTANT: Backlog Location**
Always check `.anomalon/sprints/{N}/ooutwire_backlog.md` first for sprint objectives.
This file contains the authoritative backlog from ooutwire. Do NOT use other
similarly-named files in subdirectories (e.g., `sprints_logos_news_engine/`).

**Ratified Roadmap Supersedes Prior Plans**
When a ratified roadmap document exists (e.g., `FINAL_SPRINT_ROADMAP.md` from a
multi-model debate or council consensus), it is the **sole source of truth** for
sprint stories, points, and scope. Do NOT reconcile or merge with older backlog
plans that predate the ratified document -- use the ratified stories directly.
Old plans in `backlog/` that conflict with the ratified roadmap are superseded.

**Source:** Sprint 107 planning session -- user correction (2026-02-05)

**MCP Directory Conventions**
The canonical MCP directories live under `.anomalon/`, NOT `.claude/`:

| Purpose | Path | Notes |
|---------|------|-------|
| Primary agents | `.anomalon/agents/` | ~160 agent definitions |
| MCP skills | `.anomalon/skills/` | Agent invocation skills |
| Claude Code agents | `.claude/agents/` | Secondary (~29 agents, subset) |
| Claude Code skills | `.claude/skills/` | Slash-command skills only |

When referencing agent or skill paths in stories, use `.anomalon/` paths for MCP
server resources. Use `.claude/` paths only for Claude Code slash commands.

**Source:** Sprint 108 -- user correction (2026-02-05)

**DEPRECATED:** Any `sdlc/` path references are stale. The `sdlc/` directory was renamed to `.anomalon/` and double-nested paths were flattened (`sdlc/agents/agents/` → `.anomalon/agents/`, `sdlc/skills/skills/` → `.anomalon/skills/`).

**Source:** Sprint 112 session -- path rename correction (2026-02-05)

### Step 2: Load Blackrod Identity

Call MCP to get Blackrod's full prompt:

```
mcp__agents__get_agent_prompt(agent_name="blackrod")
```

### Step 3: Read Workflow Prompt

Read the workflow-specific prompt:

```
Read(file_path=".anomalon/prompts/workflows/sprint_planning.md")
```

### Step 4: Create Sprint Folder

Ensure sprint folder exists:

```bash
mkdir -p .anomalon/sprints/{sprint_number}/0_planning_documents
mkdir -p .anomalon/sprints/{sprint_number}/1_issues
```

### Step 5: Submit BLOB1 (Evaluation START)

```python
mcp__agents__submit_evaluation_start(
    start_client_request_id=str(uuid4()),
    sprint_id=int(sprint_number),
    agent_code="blackrod",
    task_code=f"SPRINT-{sprint_number}-PLANNING",
    predictions={
        "p_success": 0.75,
        "planning_will_complete_on_time": 0.80,
        "all_stories_estimated": 0.85,
        "zero_critical_blockers": 0.90
    }
)
# Save epistemic_state_id for BLOB2
```

### Step 6: Enter Planning Mode

**MANDATORY:** Enter planning mode before any code changes.

```
EnterPlanMode()
```

In planning mode:

- Present sprint goal to user and establish sprint scope
- Read backlog/roadmap documents to define stories
- Explore codebase for current state
- Design implementation approach
- Get user approval before executing

**Gate:** Do NOT proceed past this step until the sprint goal is established and stories are defined. Steps 7-10 depend on knowing what stories exist.

### Step 7: Produce Parsed Plan (Single Pipeline)

Execute the workflow defined in `.anomalon/prompts/workflows/sprint_planning.md`: **Backlog Item → Parsed Plan**. No ghost participants (no product_owner, developers_dev, sprint_architect, scrum_master, tester, devops step-agents). Blackrod (orchestrator) produces the three hard-coded artifacts: `sprint_{N}_plan.md`, `kickoff.md`, `quality_gates.md` in `.anomalon/sprints/{N}/`.

### Step 8: Pre-Sprint Code Audit (Scoped to Defined Stories)

**Prerequisite:** Sprint stories must be defined (Steps 6-7 complete).

Audit the codebase for pre-existing work that may affect **the defined stories**:

```bash
# Check for existing implementations related to DEFINED sprint stories
Grep(pattern="<story_keyword>", path="backend/")
Grep(pattern="<story_keyword>", path="mcp_servers/")

# Check for TODO/FIXME markers in affected areas
Grep(pattern="TODO|FIXME", path="backend/")

# Review recent commits for related work
git log --oneline -20 --all | grep -i "<story_keyword>"
```

**Purpose:**

- Identify partially implemented features (adjust estimates down)
- Find existing code that can be reused
- Discover tech debt that may block stories
- Avoid duplicate work

**Scoping rule:** Only audit paths and keywords relevant to the stories defined in Steps 6-7. Do NOT run broad codebase scans before the sprint goal is known.

**Document findings in** `.anomalon/sprints/{N}/0_planning_documents/code_audit.md`

#### Pre-Sprint Discovery Checklist (MANDATORY)

**CRITICAL:** Run this checklist BEFORE finalizing story estimates to avoid verification sprints.

| Check | Command (Windows) | Command (Unix) | Story Types |
|-------|-------------------|----------------|-------------|
| Test file exists | `test -f tests/test_<feature>.py && echo EXISTS` | Same | Test coverage stories |
| Content file exists | `test -f anomalon/.../section.md && echo EXISTS` | Same | Content/lesson stories |
| API endpoint exists | `grep -r "def <endpoint>" backend/api/` | Same | API stories |
| Component exists | `test -f frontend/src/components/<Name>.tsx && echo EXISTS` | Same | Frontend stories |
| Migration exists | `ls backend/alembic/versions/*<keyword>*` | Same | Schema stories |

**Discovery Commands by Story Type:**

```bash
# For test coverage stories
test -f tests/test_<feature>.py && echo "TEST EXISTS - mark story pre-complete"

# For content/lesson stories
ls anomalon/triangles_distinction_to_everything/lesson_*/en/<section>*.md 2>/dev/null && echo "CONTENT EXISTS"

# For API endpoint stories
grep -rn "def <function_name>" backend/api/ && echo "ENDPOINT EXISTS"

# For skill update stories
test -f .claude/skills/<skill>/SKILL.md && echo "SKILL EXISTS"

# Count existing tests for a module
grep -c "def test_" tests/test_<module>.py 2>/dev/null || echo "0 tests"
```

**If Discovery Finds Pre-Existing Work:**

1. **Verify acceptance criteria** - Does existing code meet all criteria?
2. **Run quality gates** - Do tests pass? Is code lint-clean?
3. **Mark story as pre-complete** in sprint plan (see Reference: Async Work Tracking Protocol)
4. **Adjust estimates** - Reduce points if partial implementation exists

**Discovery Checklist Template:**

```markdown
## Pre-Sprint Discovery Checklist

Sprint: {N}
Date: YYYY-MM-DD

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| STORY-{N}-001 | `test -f tests/test_foo.py` | EXISTS | Mark pre-complete |
| STORY-{N}-002 | `grep "def bar" backend/` | NOT FOUND | Estimate as planned |
| STORY-{N}-003 | `ls anomalon/.../003.*.md` | 5 files exist | Verify completeness |
```

**Source:** Sprint 074 retrospective (verification sprint prevention) - STORY-074-0-002

### Step 9: External Research Integration (Scoped to Defined Stories)

**Prerequisite:** Sprint stories must be defined (Steps 6-7 complete).

Research external skill sources when relevant to **the defined stories**:

| Source | URL | Notes |
|--------|-----|-------|
| SkillsMP | skillsmp.com | 87,000+ community skills |
| ScriptByAI | scriptbyai.com/claude-code-resource-list | Curated resources |
| ClaudeSkills | claudeskills.info | Skill collections |
| obra/superpowers | GitHub | Quality patterns |

Use WebFetch/WebSearch to gather insights scoped to the stories defined in Steps 6-7. Do NOT run broad research before the sprint goal is known.

**Document findings in** `.anomalon/sprints/{N}/external_skills_research.md`

**Source:** Sprint 069 - user preference for thorough planning with external research

### Step 10: Test Quality Review of Stories (MANDATORY - SOVIET INSPECTOR)

**CRITICAL:** Before finalizing stories, invoke test-quality to validate test requirements.

For EACH story that adds/modifies code:

1. **Verify "Test Requirements" section exists** in story definition
2. **Verify test file path is specified** (not "TBD" or empty)
3. **Verify assertion quality criteria are defined**

```python
# Gate Logic
for story in stories:
    if story.adds_or_modifies_code:
        if not story.test_requirements:
            VETO(f"STORY-{story.id} missing Test Requirements section")
        if not story.test_file_path or story.test_file_path in ["TBD", ""]:
            VETO(f"STORY-{story.id} has no test file path specified")
        if not story.assertion_quality_criteria:
            VETO(f"STORY-{story.id} missing assertion quality criteria")
```

**VETO Action:**

```
IF any story lacks proper test requirements:
  OUTPUT: "SPRINT PLANNING BLOCKED by test-quality inspector"
  OUTPUT: "Story {STORY-ID} missing test requirements. Cannot proceed."
  STOP: Do not finalize sprint plan until fixed
```

**Required Story Test Section Format:**

```markdown
### Test Requirements
- [ ] Test type: (unit/integration/e2e)
- [ ] Test file: path/to/test_file.py (MUST be specific path)
- [ ] Coverage target: X%
- [ ] **Assertion quality criteria:**
  - [ ] Exact counts tested (no `>= 1` when specific count known)
  - [ ] All claimed behaviors have corresponding assertions
  - [ ] Downgrade tested (if migration story)
  - [ ] No tautological assertions (`assert True`, etc.)
```

**Source:** Sprint Workflow Quality Enforcement (Soviet Inspector Model)

### Step 11: Create Artifacts

Create in `.anomalon/sprints/{N}/`:

- `sprint_{N}_plan.md` - Full sprint plan
- `kickoff.md` - Kickoff document
- `quality_gates.md` - Quality criteria

### Step 12: Submit BLOB2 (Evaluation END)

```python
mcp__agents__submit_evaluation_end(
    end_client_request_id=str(uuid4()),
    epistemic_state_id=<from_blob1>,
    agent_code="blackrod",
    actuals={
        "actual": 1,  # or 0 if failed
        "planning_completed_on_time": True,
        "stories_estimated": 12,
        "critical_blockers": 0
    },
    outcome={"status": "complete"}
)
```

### Step 13: Request Handoff

After completion, inform user:

```
SPRINT_PLANNING COMPLETE

Artifacts created:
- .anomalon/sprints/{N}/sprint_{N}_plan.md
- .anomalon/sprints/{N}/kickoff.md
- .anomalon/sprints/{N}/quality_gates.md

NEXT: Run /sprint-review to initiate sprint_planning_review workflow
```

---

## Reference: Async Work Tracking Protocol

This protocol applies when code audit (Step 8) reveals that sprint stories are **already implemented** (partially or fully). It is not a numbered planning step -- it is invoked as needed during audit.

### Identifying Pre-Completed Work

During planning, stories may be discovered as already complete if:

- Code exists that fulfills acceptance criteria
- Feature was implemented in a previous session without formal sprint tracking
- Work was done between sprints or during async development

### Marking Stories as Pre-Complete

In the sprint plan, mark pre-completed stories with:

```markdown
### [STORY-{N}-00X] Title

**Status**: COMPLETE (pre-existing implementation verified)

#### Acceptance Criteria
- [x] Criterion 1 (verified: path/to/file.py:123)
- [x] Criterion 2 (verified: path/to/other.py:456)

#### Pre-Completion Notes
- **Discovered**: YYYY-MM-DD during sprint planning code audit
- **Evidence**: [file paths, commit hashes, test results]
- **Verification**: [what was checked to confirm completion]
```

### Verification Sprint Pattern

When **all stories** are pre-complete during sprint execution:

1. **During Execution**: Document as a "verification sprint" in sprint plan
2. **Run Quality Gates**: Still execute all quality checks (tests, lint, security)
3. **In Retrospective**: Record in metrics with note "verification sprint"

```markdown
## Metrics

| Metric | Planned | Actual |
|--------|---------|--------|
| Stories | 7 | 7 (100%) |
| Points | 18 | 18 (100%) |

**Finding:** Sprint {N} was a "verification sprint" - all work had been
completed in prior sessions. Sprint execution validated deliverables and
ran quality gates.
```

4. **Action Item**: If this pattern recurs, consider:
   - More frequent sprint execution to catch completed work sooner
   - Explicit "development sprint" vs "verification sprint" distinction
   - Better tracking of work done between sprints

### Retrospective Handling

When documenting sprints with pre-completed work:

- Acknowledge the pattern in "What Could Improve"
- Track as action item: improve async work tracking
- Do NOT artificially inflate velocity - note actual development timing
- Consider cleanup sprint if process improvements needed

**Source**: Sprint 046 retrospective (verification sprint pattern discovered)

### Real-Time Async Work Tracking

To **prevent** verification sprints, track work as it happens:

**When work is done outside a sprint:**

1. **Create async work log** in current or next sprint folder:

   ```
   .anomalon/sprints/{N}/async_work_log.md
   ```

2. **Log format:**

   ```markdown
   ## Async Work Log

   ### YYYY-MM-DD: [Brief Description]
   - **What:** [What was implemented]
   - **Why:** [Why it was done outside sprint]
   - **Files:** [Key files changed]
   - **Commit:** [Commit hash if applicable]
   - **Points estimate:** [Rough estimate]
   - **Sprint impact:** [Which planned story this affects, if any]
   ```

3. **During next sprint planning:**
   - Review async_work_log.md
   - Mark affected stories as pre-complete or adjust scope
   - Include async work in velocity calculations

**When to log async work:**

- Bug fixes done urgently outside sprint
- Exploratory work that resulted in implementation
- User-requested changes between sprints
- Opportunistic improvements during other work

**REMINDER:** When implementing ANY feature outside an active sprint:

1. Stop and ask: "Should I log this in async_work_log.md?"
2. If the work would take more than 1 story point (>1 hour), LOG IT
3. If the work affects any planned story in any sprint, LOG IT

**Creating async_work_log.md:**

Create the log file when:

- Starting unplanned implementation work
- Completing a bug fix outside sprint context
- Finishing exploratory work that resulted in code changes

```bash
# Create async work log for next sprint
touch .anomalon/sprints/{NEXT_SPRINT}/async_work_log.md
```

**Async Work Log Template:**

```markdown
# Async Work Log

This file tracks work completed outside formal sprint execution.
Review during sprint planning to identify pre-completed stories.

---

## Entry Template

### YYYY-MM-DD: [Brief Description]

- **What:** [What was implemented - be specific]
- **Why:** [Why it was done outside sprint]
- **Files Changed:**
  - `path/to/file1.py` - [what changed]
  - `path/to/file2.py` - [what changed]
- **Tests Added/Modified:** [test file paths or "none"]
- **Commit:** [commit hash if applicable, or "uncommitted"]
- **Points Estimate:** [1/2/3/5/8]
- **Sprint Impact:** [STORY-XXX-YYY or "none"]
- **Quality Gates Run:** [y/n - did you run tests/lint?]

---
```

**Source**: Sprint 053 retrospective action item (STORY-053-0-001), Sprint 074 action item (STORY-074-0-001)

---

## Reference: Sprint Pivot Process

This process applies when sprint scope changes significantly mid-flight. It is not a numbered planning step -- it is invoked as needed during execution.

### Pivot Triggers

A pivot is required when:

- User requests fundamentally different work than planned
- Blocker makes original plan unachievable
- External priority change (e.g., production incident)
- Discovery during execution invalidates original stories

A pivot is NOT required for:

- Minor story adjustments (clarification, small scope tweaks)
- Story reordering within same sprint goal
- Adding small related stories under original theme

### Pivot Approval

```
IF pivot requested:
  1. DOCUMENT pivot reason in sprint folder
  2. GET user approval for new direction
  3. UPDATE sprint plan with new stories
  4. KEEP original plan for comparison
  5. PROCEED with new scope
```

### Pivot Documentation

Create `.anomalon/sprints/{N}/pivot.md`:

```markdown
# Sprint {N} Pivot

**Date:** YYYY-MM-DD
**Original Goal:** [original sprint goal]
**New Goal:** [revised sprint goal]
**Reason:** [why pivot was necessary]

## Original Stories (Cancelled/Deferred)

| Story | Points | Disposition |
|-------|--------|-------------|
| STORY-{N}-001 | X | Cancelled / Deferred to Sprint {M} |

## New Stories (Added)

| Story | Points | Rationale |
|-------|--------|-----------|
| STORY-{N}-NEW-001 | X | [why added] |

## Approval

- [ ] User approved pivot
- [ ] Original plan preserved
- [ ] New stories defined
- [ ] Retrospective will track pivot outcome
```

### Retrospective Integration

When a sprint pivots, the retrospective MUST include:

```markdown
## Sprint Pivot Analysis

| Metric | Planned | Actual (Post-Pivot) |
|--------|---------|---------------------|
| Original stories | X | Y completed |
| Pivot stories | Z | W completed |
| Total points | A | B |

**Pivot Effectiveness:**
- Was the pivot justified? [y/n + evidence]
- What was learned? [lessons]
- Process improvement: [if any]
```

**Source**: Sprint 058 Retrospective Action Item #2

## Story Point Scale

| Points | Description | Duration |
|--------|-------------|----------|
| 1 | Trivial | < 1 hour |
| 2 | Small | 1-4 hours |
| 3 | Medium | 1 day |
| 5 | Large | 2-3 days |
| 8 | Very large | ~1 week |
| 13 | Epic | Split it |

**Estimation note:** Test count estimates in story verification sections should use "minimum N" rather than exact counts. Delivery routinely exceeds planned test counts as edge cases are discovered during implementation.

## Performance Considerations

When planning stories that involve auto-telemetry or automatic instrumentation:

- **Database traffic impact**: Evaluate if automatic tracking creates excessive writes
  - As a planning heuristic, avoid features that are expected to add more than ~50 additional writes per minute per active user. This is an illustrative default only and should be recalibrated based on the actual write capacity, SLOs, and headroom of the target database.
  - Also avoid designs that would increase overall database write volume by more than ~10% during current peak traffic periods without a capacity plan. Treat this as a starting threshold and adjust it in collaboration with the owning infrastructure/DBA team using current capacity planning and observability data.
- **invoke_skill with auto-BLOB**: Defer if it would trigger writes on every skill invocation
  - Prefer sampling (e.g., record 1 in N calls) or summarised metrics instead of storing a full BLOB on every invocation.
- **Batch vs real-time**: Prefer batched approaches for high-frequency operations
  - As a rule of thumb, target batches of at most ~1,000 additional writes and space them at least 5 minutes apart for non-critical telemetry. This batching guidance is a generic heuristic and should be tuned to the system's throughput limits and latency requirements.

If ooutwire rejects a story for "too much traffic", mark it as deferred and:

- Document the estimated additional writes per minute and batching strategy in the story's **Technical Notes**.
- Capture the specific performance concern and any proposed mitigations in the sprint retrospective.

## Test Checklist

**MANDATORY:** Every story that adds or modifies code MUST include test requirements.

### Story Test Requirements

| Story Type | Required Tests |
|------------|----------------|
| New React component | At least 1 render test in `.test.tsx` |
| Component modification | Update existing tests, no regression |
| New API endpoint | pytest for happy path + error cases |
| Backend modification | Update existing tests, no regression |
| New utility/service | Unit tests for public methods |

### Pre-Merge Test Checklist

Before marking any story as DONE, verify:

- [ ] New code has corresponding test file
- [ ] All tests pass locally (`npm run test:react:run`, `pytest tests/`)
- [ ] Coverage not regressed (`pytest --cov=backend`)
- [ ] No components without tests

### Test File Naming Convention

| Code File | Test File |
|-----------|-----------|
| `MyComponent.tsx` | `MyComponent.test.tsx` |
| `my_service.py` | `test_my_service.py` |
| `utils.ts` | `utils.test.ts` |

## Expansive Story Format (MANDATORY)

Every story in `sprint_0NN_plan.md` MUST follow this expanded format to ensure machine-readable contracts.

```markdown
## [STORY-{SPRINT}-{NUM}] Title

**As a** <user type>
**I want** <goal>
**So that** <benefit>

### Acceptance Criteria
- [ ] Criterion 1
- [ ] Criterion 2

### Test Requirements
- [ ] Test type: (unit/integration/e2e)
- [ ] Test file: path/to/test_file
- [ ] Coverage target: X%
- [ ] **Assertion quality criteria:**
  - [ ] Exact counts tested (no `>= 1` when specific count known)
  - [ ] All claimed behaviors have corresponding assertions
  - [ ] Downgrade tested (if migration story)
  - [ ] No tautological assertions (`assert True`, etc.)

### Technical Notes
- Implementation approach
- Dependencies

### Estimate
- Points: X
- Complexity: Low/Medium/High
```

**Test count phrasing:** When specifying test counts in the Test Requirements or Verification sections, use "minimum N tests" rather than exact counts. Implementation often discovers additional edge cases that warrant more tests than originally estimated.

**Source:** Sprint 114 -- planned 29 tests, delivered 47; exact counts create false expectations

## Graphiti Integration Notes (Sprint 047 Learnings)

When working with graphiti-core v0.26+:

- Use `build_indices_and_constraints()` not `build_indices()`
- Use `EpisodeType.text` enum, not string for `source` parameter
- cross_encoder defaults to OpenAI; use NoOpCrossEncoder class to bypass
- Anthropic+VoyageAI is viable alternative to OpenAI (VoyageAI key starts with `pa-`)
- VoyageAI free tier has 3 RPM limit; add payment method for production use

**Source**: Sprint 047 E2E validation (STORY-047-001)

## UROS Tier Mapping

| Sprint Phase | UROS Tier | CODEX Lambda | Sovereign Role | 4E Mode |
|-------------|-----------|-------------|---------------|---------|
| Sprint Planning | Tier 15 | LAMBDA-161 | Analyst | Embedded |
| Story Definition | Tier 11 | LAMBDA-129 | Inspector | Enacted |
| Quality Gates | Tier 14 | LAMBDA-151 | Analyst | Extended |
| Code Audit | Tier 7 | LAMBDA-046 | Analyst | Embodied |

**Source:** anomalon_kernel/agents_mcp/workflow/domain/primitives.py — WorkflowLambdaMapping

## Related Skills

| Skill | Relationship |
|-------|--------------|
| sprint-review | Next step: validates this plan before execution |
| sprint-execution | Consumes this plan to guide development |
| sprint-retrospective | Reviews outcomes of plans created here |
| blackrod | Enforces quality gates defined in this plan |
| **test-quality** | Design-time test quality criteria |
| commit | Used for committing planning documents |

**Family:** sprint-workflow (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED, EVIDENCE_BASED

Summary:

- All plans require ooutwire approval before execution (APPROVAL_REQUIRED)
- Story estimates must be justified with evidence (EVIDENCE_BASED)
- Quality gates must be measurable and enforceable

## Next Workflow

After `/sprint-planning` completes, run `/sprint-review` to initiate the sprint_planning_review workflow.
