---
name: sprint-retrospective
description: Kickoff the sprint_retrospective workflow. All SADC architects present (1 min each), lessons learned captured. Use after /sprint-execution completes. Triggers on "/sprint-retrospective", "retro", "retrospective".
---

--- yaml
anomalon:
  category: sprint-workflow
  uros_mapping: UROS-3
  families: [sprint-workflow]
  status: Crystallized
  invariance_level: Tier 15
  codex_ref: .codex/skill/sprint-workflow/sprint-retrospective.codex
  lambda_id: LAMBDA-170
  sovereign_role: Inspector
  care_tradition: "The loop closes only when every lesson is crystallized."
  embodiment_anchor: "engine/substrate/anthropic_api"
---

# Sprint Retrospective Workflow

This skill initiates the **sprint_retrospective** workflow with Scrum Master facilitating and all architects presenting.

## When to Activate

```
/sprint-retrospective      # Retro for current sprint
/sprint-retrospective 014  # Retro for sprint 014
```

## Automatic Workflow Trigger (MANDATORY)

**CRITICAL:** After `/sprint-devops-review` completes, invoke `/sprint-retrospective` automatically WITHOUT asking user. The full workflow is:

```
/sprint-execution → /sprint-devops-review → /sprint-retrospective
```

Never ask "what's next?" between these steps. Execute the full workflow automatically.

**Source:** Sprint 061 - explicit correction: "WE NEED TO REVIEW THESE SPRINTS THE SAME WAY EVERY TIME"

## Prerequisites

- Sprint execution completed via `/sprint-execution`
- Sprint DevOps review completed via `/sprint-devops-review`
- Sprint metrics available

## Pre-Gate: Check Git for Executed Sprint

Before running the document gate, check if the sprint was already committed:

```bash
git log --oneline --grep="sprint-{NNN}" -- | head -5
```

If a commit exists but completion.md is missing, CREATE completion.md from
the commit contents rather than blocking the retrospective. The commit IS
the evidence of execution.

**Source:** Sprint 113-0 session -- retro blocked for missing completion.md
when sprint was already committed

## Web Edit Scan (Pre-Gate)

**CRITICAL:** Before running retrospective, scan for uncaptured web edits that bypassed the standard workflow.

```bash
git log --oneline --since="7 days ago" --grep="^Update " -- ".claude/skills/" "anomalon_kernel/.skills/"
```

If results found:

- **WARNING:** "{N} uncaptured GitHub web edits detected in last 7 days."
- **ACTION:** Review the edits. If they contain uncaptured learnings, run `/autoskill` before proceeding.

**Why:** Web edits bypass pre-commit hooks and CI validation. They represent a "Silent Drift" in skill knowledge that must be captured to maintain the Fidelity of the Functor.

**Source:** Sprint 153 improve-autoskill P1 recommendation (2026-02-13).

## Pre-Retrospective Gate (MANDATORY)

**CRITICAL - HARD BLOCK:** Before running retrospective, verify sprint followed proper PPT workflow.

### Gate Check

```bash
SPRINT_DIR=".anomalon/sprints/{NNN}"
MISSING=""

# Planning phase documents
test -f "$SPRINT_DIR/kickoff.md" || MISSING="$MISSING kickoff.md"
test -f "$SPRINT_DIR/quality_gates.md" || MISSING="$MISSING quality_gates.md"
test -f "$SPRINT_DIR/sprint_{NNN}_plan.md" || MISSING="$MISSING sprint_{NNN}_plan.md"
test -f "$SPRINT_DIR/review.md" || MISSING="$MISSING review.md"

# Execution phase documents
test -f "$SPRINT_DIR/completion.md" || MISSING="$MISSING completion.md"

if [ -n "$MISSING" ]; then
  echo "HARD BLOCK: Missing:$MISSING"
  echo "Sprint did not follow proper PPT workflow"
else
  echo "PASS - All prerequisite documents exist"
fi
```

### Gate Logic

```
REQUIRED_DOCS = [
  "kickoff.md",
  "quality_gates.md",
  "sprint_{N}_plan.md",
  "review.md",
  "completion.md"
]

missing = []
FOR each doc in REQUIRED_DOCS:
  IF doc does NOT exist:
    missing.append(doc)

IF missing is NOT empty:
  STOP retrospective immediately
  OUTPUT: "❌ HARD BLOCK: Cannot run retrospective. Missing: {missing}"
  OUTPUT: "Sprint {NNN} did not follow proper PPT workflow."
  OUTPUT: "ACTION: Create missing documents or mark sprint as INCOMPLETE"
  EXIT without running retrospective

IF all docs exist:
  PROCEED with retrospective
```

### Error Messages

| Condition | Message |
|-----------|---------|
| Missing planning docs | `❌ HARD BLOCK: Sprint {NNN} missing planning docs: [list]. Cannot retrospect incomplete workflow.` |
| Missing completion.md | `❌ HARD BLOCK: Sprint {NNN} has no completion.md. Run /sprint-execution first.` |
| All gates pass | `✓ Pre-retrospective gate PASSED. All 5 prerequisite documents verified.` |

**NO EXCEPTIONS:** A retrospective for a sprint that skipped planning is meaningless - we can't learn from a process we didn't follow.

**Source:** PPT failures in Sprints 062, 063 (2026-01-30)

## Required Sprint Documents

### Stage: Planning (must exist)

**Directories:**

- `0_planning_documents/`
- `1_issues/`

**Files:**

- `backlog.md` (optional - ooutwire input)
- `kickoff.md`
- `quality_gates.md`
- `sprint_0NN_plan.md`

### Stage: Review (must exist)

**Files:**

- `review.md`

### Stage: Retrospective (this skill creates)

**Files:**

- `completion.md`
- `retrospective.md`

---

## Workflow Overview

| Step | Duration | Participants | Purpose |
|------|----------|--------------|---------|
| 1 | 5 min | scrum_master | Open retro, present metrics |
| 2 | 15 min | all architects | 1 min each: what went well/poorly |
| 3 | 10 min | blackrod | Quality assessment |
| 4 | 15 min | all | Action items |
| 5 | 5 min | scrum_master | Close and document |

## Instructions

### Step 1: Load Facilitator

```python
mcp__agents__get_agent_prompt(agent_name="scrum")
```

### Step 2: Submit BLOB1

Scrum Master submits evaluation START.

### Step 3: Present Sprint Metrics

Scrum Master presents:

- Stories completed vs planned
- Points delivered vs committed
- Quality gate pass rate
- Blocker count and resolution time
- Team velocity trend
- **Async work discovered** (pre-complete stories from code audit)

**Async Work Check:**

- [ ] Review `.anomalon/sprints/{N}/async_work_log.md` if it exists
- [ ] Note any work done between sprints that affected this sprint
- [ ] If verification sprint pattern occurred, flag for process discussion

### Step 4: Soviet Inspector Retrospective Report (MANDATORY)

During the metrics presentation, include test-quality enforcement statistics for the sprint.

**Gather Inspector Metrics:**

```bash
# Count VETO events in sprint logs (if tracked)
grep -r "VETO" .anomalon/sprints/{N}/ | wc -l

# Count weak assertions found and fixed
git log --oneline --grep="weak assertion" -- tests/

# Run final inspector check on all tests
python scripts/test_quality_inspector.py tests/ --verbose
```

**Present in Retrospective:**

| Metric | Value | Notes |
|--------|-------|-------|
| VETO events issued | X | Times inspector blocked workflow |
| Stories blocked by inspector | Y | Stories that failed pre-DONE gate |
| Commits blocked by inspector | Z | Commits rejected for test quality |
| Violations found and fixed | N | Total weak assertions corrected |
| Final test quality status | PASS/FAIL | Current state at sprint end |

**Include in retrospective.md:**

```markdown
## Soviet Inspector Report

### Test Quality Enforcement Metrics

| Metric | Value |
|--------|-------|
| VETO events | X |
| Stories blocked | Y |
| Commits blocked | Z |
| Violations fixed | N |

### Lessons Learned: Test Quality

- What patterns triggered VETOs?
- Were any VETOs overridden? By whom? Why?
- Should any new patterns be added to inspector?
- Were there false positives that need tuning?

### Action Items

| Action | Owner | Priority |
|--------|-------|----------|
| [Pattern to add/remove] | [Agent] | [P1/P2] |
```

**Why mandatory:** Without tracking enforcement metrics, we cannot measure whether the Soviet Inspector is effective or needs tuning.

**Source:** Sprint Workflow Quality Enforcement (Soviet Inspector Model)

### Step 5: Architect Lightning Rounds (1 min each)

Each architect presents:

- **What went well**
- **What could improve**
- **One action item**

Participants:

```python
architects = [
    "developers_dev (level=architect)",
    "database_sme",
    "devops_dev (level=architect)",
    "security_dev (level=architect)",
    "qa_dev (level=architect)",
]
```

### Step 6: Blackrod Assessment

Blackrod presents:

- Quality enforcement summary
- Blockers destroyed
- Escalations handled
- Team health assessment
- **Test quality metrics** (weak assertions found/fixed)

### Step 7: Action Items

Capture:

- **Start doing:** New practices to adopt
- **Stop doing:** Practices to abandon
- **Continue doing:** Practices working well

### Step 8: Create Cleanup Sprint (MANDATORY)

**CRITICAL:** Action items MUST become tracked stories. Do NOT skip this step.

**NO JUDGMENT CALLS:** Do not assess whether items "warrant" a cleanup sprint.
If there are action items, create the sprint. The rule is binary:

- Action items exist → Create Sprint N-0
- No action items → No cleanup sprint needed

Violation of this step triggers Blackrod escalation. (Sprint 041 Learning)

For each action item from the retrospective:

1. Create `.anomalon/sprints/{N}-0/` directory (cleanup sprint)
2. Write `sprint_{N}-0_plan.md` with stories for EACH action item
3. Link action items in retrospective to their story codes

```bash
mkdir -p .anomalon/sprints/{N}-0
```

```markdown
# Sprint {N}-0: Cleanup Sprint

**Source:** Sprint {N} Retrospective Action Items

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-{N}-0-001: [Action Item 1] | X | P1 | owner | Retro Action #1 |
| STORY-{N}-0-002: [Action Item 2] | X | P2 | owner | Retro Action #2 |
...
```

**Why mandatory:** Action items documented but not tracked get lost. Every retrospective that produced action items MUST produce a cleanup sprint. Sprint N-0 must complete before Sprint N+1 starts.

**CRITICAL:** After creating the cleanup sprint, inform user to run the FULL workflow:

```
NEXT: Run /sprint-planning {N}-0 to begin cleanup sprint workflow
```

Do NOT offer to skip directly to execution. Cleanup sprints require:
`/sprint-planning` → `/sprint-review` → `/sprint-execution` → `/sprint-retrospective`

**Source:** Sprint 061-0 - cleanup sprints need full workflow like primary sprints

### Step 9: Capture Technical Debt and Deferred Work (MANDATORY)

**CRITICAL:** All technical debt and deferred items MUST be tracked in the NEXT sprint's plan.

When writing the retrospective, capture in the "Technical Debt Created" table:

- Missing tests identified (e.g., "Navigation component tests missing")
- Deferred stories that didn't fit current sprint
- Code quality issues discovered but not fixed
- Accessibility, performance, or security gaps

For EACH item, specify:

| Item | Priority | Target Sprint |
|------|----------|---------------|
| [Specific debt item] | High/Medium/Low | {N+1} or {N+2} |

Then in the NEXT sprint's plan (or a dedicated tech debt sprint):

1. Create stories from each tech debt item
2. Include "Source: Sprint {N} Retrospective" in story description
3. Add to "Tech Debt Tracking" table in quality_gates.md

**Why mandatory:** Tech debt that isn't tracked compounds. Missing tests lead to regressions. Deferred work that isn't captured is work that will be rediscovered painfully later.

### Step 9.5: Batch Signal Extraction (MANDATORY AUTOMATED GATE)

**CRITICAL:** Before documenting the retrospective, run batch signal extraction to mine patterns from the sprint's EventSpine log.

```python
from anomalon_kernel.agents_mcp.handlers.crystallizer_handlers import run_crystallizer_scan

# Extract signals from sprint execution logs
result = run_crystallizer_scan(
    sprint_id=sprint_number,
    dry_run=False,
    threshold=3  # Crystallize patterns with 3+ occurrences
)

signals = {
    "patterns_detected": result.get("patterns_detected", 0),
    "patterns_crystallized": result.get("patterns_crystallized", 0),
    "new_constants": result.get("new_constants", []),
}
```

**Gate Logic:**

```
IF signals["patterns_detected"] == 0:
  OUTPUT: "WARNING: No patterns detected in EventSpine for Sprint {N}."
  OUTPUT: "Verify EventSpine dual-write is enabled."
  # SOFT gate — proceed but flag for investigation

IF signals["patterns_crystallized"] > 0:
  OUTPUT: f"CRYSTALLIZED: {signals['patterns_crystallized']} patterns promoted to Bedrock constants"
  # Record in retrospective.md under Signal Extraction Report

IF signals["patterns_detected"] > 0 AND signals["patterns_crystallized"] == 0:
  OUTPUT: f"PENDING: {signals['patterns_detected']} patterns detected but below crystallization threshold"
  OUTPUT: "Will accumulate across sprints."
```

**Signal Extraction Report Template (add to retrospective.md):**

```markdown
## Signal Extraction Report (P4 — Batch Signal Extraction)

| Metric | Value |
|--------|-------|
| Patterns Detected | {patterns_detected} |
| Patterns Crystallized | {patterns_crystallized} |
| New Bedrock Constants | {count} |
| EventSpine Events Scanned | {events_scanned} |

### Crystallized Patterns

| Pattern ID | Occurrences | Status | Bedrock Constant |
|-----------|-------------|--------|-----------------|
| PAT-001 | N | Crystallized | CONST_NAME |
```

**Source:** Sprint 151 mandate — Batch Signal Extraction as mandatory automated gate

### Step 9.6: Web Edit Detection (MANDATORY AUTOMATED GATE)

**CRITICAL:** Detect any edits made via GitHub web interface during the sprint that bypassed the standard workflow.

```bash
# Detect web edits in sprint branch commits
git log --format="%H %s" sprint-{N}..HEAD | while read hash msg; do
  # Check if commit was made via GitHub web (no GPG signature + single-file change)
  file_count=$(git diff-tree --no-commit-id --name-only -r "$hash" | wc -l)
  author_email=$(git log -1 --format="%ae" "$hash")

  if [[ "$author_email" == *"users.noreply.github.com"* ]] && [[ "$file_count" -le 2 ]]; then
    echo "WEB_EDIT_DETECTED: $hash — $msg"
  fi
done
```

**Gate Logic:**

```
IF web_edits_detected > 0:
  OUTPUT: f"WARNING: {web_edits_detected} web edits detected during Sprint {N}"
  OUTPUT: "Web edits bypass pre-commit hooks and CI validation."
  OUTPUT: "ACTION: Verify each web edit passes sovereign_inversion.py"

  # Run sovereign inversion on affected files
  for edit in web_edits:
    run_sovereign_inversion(edit.files)

  # NOT a hard block, but MUST be documented in retrospective
  ADD_TO_RETROSPECTIVE: "Web Edit Audit" section
```

**Web Edit Audit Template (add to retrospective.md):**

```markdown
## Web Edit Audit (P2 — Web Edit Detection)

| Commit | Author | Files Changed | Sovereign Inversion | Status |
|--------|--------|---------------|---------------------|--------|
| {hash} | {author} | {files} | PASS/FAIL | Verified/Needs Fix |
```

**Source:** Sprint 151 mandate — Web Edit Detection as mandatory automated gate

### Step 10: Document

Create `.anomalon/sprints/{N}/retrospective.md` (Meta-Learning table is filled in Step 13; hashes are produced in Steps 11–12 and recorded in Step 13):

```markdown
# Sprint {{SPRINT_NUMBER}} Retrospective

**Date:** YYYY-MM-DD
**Facilitator:** Scrum Master

## Metrics

| Metric | Planned | Actual |
|--------|---------|--------|
| Stories | X | Y |
| Points | X | Y |
| Quality Gates | 100% | Z% |

## What Went Well

- [List]

## What Could Improve

- [List]

## Action Items

| Action | Owner | Due |
|--------|-------|-----|
| [Action] | [Agent] | [Date] |

## Team Health

[Blackrod assessment]

## Deferred Work (from Plan)

| Item | Target |
|------|--------|
| [Deferred item from sprint plan] | Sprint N+1 |

## Meta-Learning (REQUIRED — retro INVALID without both hashes)

| Field | Value |
|-------|--------|
| Autoskill Hash | \<produced in Step 11, recorded in Step 13\> |
| Improve Autoskill Hash | \<produced in Step 12, recorded in Step 13\> |
```

**Source:** Sprint 122 session -- user added deferred work tracking to retrospective

### Step 10.5: CrystallizationWatchdog Final Sweep (MANDATORY)

Run the full CrystallizationWatchdog cycle as the final pre-close gate:

```python
from anomalon_kernel.engines.crystallization_watchdog import CrystallizationWatchdog

watchdog = CrystallizationWatchdog()
final_result = watchdog.run_cycle()

# Compute sprint crystallization score
crystallization_score = compute_crystallization_score(sprint_number)

OUTPUT: f"FINAL CRYSTALLIZATION SCORE: {crystallization_score:.2f}"
OUTPUT: f"  Target: 0.80+"
OUTPUT: f"  Status: {'CRYSTALLIZED' if crystallization_score >= 0.85 else 'MATURE' if crystallization_score >= 0.50 else 'GOO'}"
```

**Record in retrospective.md:**

```markdown
## Crystallization Report

| Metric | Value |
|--------|-------|
| Final Crystallization Score | {score} |
| Status | Goo / Mature / Crystallized |
| Candidates Scanned | {N} |
| Lifts Succeeded | {N} |
| Lifts Failed | {N} |
```

**Source:** Sprint 200 witness chain — Crystallization Score journey 0.68 → 0.91

### Step 11: Autoskill Latch — Run /autoskill (BLOCKING)

**CRITICAL:** The retrospective MUST NOT close until this step, Step 12, Step 13 (recording hashes in `retrospective.md`), and Step 14 (Submit BLOB2) are complete.

1. Run `/autoskill`.
2. Apply approved proposals; if any commit is made to `.claude/skills/` or `.anomalon/skills/` (e.g. `chore(autoskill):`), note the commit hash.
3. **Autoskill Hash** = that commit hash, or `none` if no skill commit was made.

### Step 12: Improve-Autoskill Latch — Run /improve-autoskill (BLOCKING)

1. Run `/improve-autoskill` (after /autoskill).
2. Apply approved improvements; if any commit is made, note the commit hash.
3. **Improve Autoskill Hash** = that commit hash, or `none` if no commit was made.

### Step 13: Record hashes in retrospective.md

Update `.anomalon/sprints/{N}/retrospective.md`: set **Autoskill Hash** and **Improve Autoskill Hash** in the Meta-Learning table. If either is missing, the artifact is INVALID and the retrospective must not be closed.

### Step 14: Submit BLOB2

Scrum Master submits evaluation END.

### Step 15: Close

```
SPRINT_RETROSPECTIVE COMPLETE

Sprint {{SPRINT_NUMBER}} retrospective documented:
- .anomalon/sprints/{{SPRINT_NUMBER}}/retrospective.md
- Meta-Learning: Autoskill Hash and Improve Autoskill Hash recorded (or none)

Action Items: X (ALL TRACKED in Sprint {{SPRINT_NUMBER}}-0)
Improvements Identified: Y
Cleanup Sprint: .anomalon/sprints/{{SPRINT_NUMBER}}-0/sprint_{{SPRINT_NUMBER}}-0_plan.md

SPRINT CYCLE COMPLETE

Next steps:
1. Execute cleanup sprint: /sprint-execution {{SPRINT_NUMBER}}-0
2. Then start next sprint: /sprint-planning {{NEXT_SPRINT}}
```

**Gate:** Do not output "SPRINT CYCLE COMPLETE" until Steps 11–14 are done and retrospective.md contains both Autoskill Hash and Improve Autoskill Hash.

## Retrospective Format

### Mad/Sad/Glad (Alternative)

- **Mad:** Frustrations
- **Sad:** Disappointments
- **Glad:** Successes

### 4Ls (Alternative)

- **Liked:** What worked
- **Learned:** New knowledge
- **Lacked:** Missing resources
- **Longed for:** Desired improvements

## Continuous Improvement

Action items from retro feed into:

1. Next sprint planning
2. Process improvements
3. Tooling updates
4. Team development

## Meta-Learning (Steps 11–13 are BLOCKING — see above)

Steps 11 (/autoskill), 12 (/improve-autoskill), and 13 (record hashes) are the **Autoskill Latch**. The retrospective artifact is INVALID without Autoskill Hash and Improve Autoskill Hash. Do not close until both are recorded.

Optional: Include in the Meta-Learning section additional metrics from the runs (e.g. Autoskill coverage %, proposals count). The **required** content is the two hashes.

### Step 16: Run /system-review (after Autoskill Latch)

As part of closing the sprint cycle, run a comprehensive system health check before declaring it complete:

```
/system-review
```

This assesses:

- Code quality (ruff, mypy)
- Architecture adherence (Clean Architecture, DDD patterns)
- CI/CD health (workflow status, blocking jobs)
- SQL/migrations (indexes, reversibility)
- Test coverage (count, coverage %)
- Security (Bandit, dependency audit)
- Skills/agents inventory

Include findings in `.anomalon/sprints/{N}/system_review.md`.

**Why mandatory:** Technical debt accumulates invisibly. Regular system reviews expose degradation before it becomes critical.

### Step 17: Run /symmetry-hunter --families-only (recommended)

Periodically verify skill family compliance:

```
/symmetry-hunter --families-only
```

This checks that all members of each family (sprint-workflow, code-quality, database, meta, testing, etc.) have required sections (Constraints, Related Skills) and flags non-compliant skills. Include the Family Compliance Report in the retrospective or in `.anomalon/sprints/{N}/symmetry_hunter_report.md`.

**Why recommended:** Keeps skill structure consistent and supports autoskill propagation; run at least every few sprints or when many skills change.

## UROS Tier Mapping

| Sprint Phase | UROS Tier | CODEX Lambda | Sovereign Role | 4E Mode |
|-------------|-----------|-------------|---------------|---------|
| Sprint Retrospective | Tier 15 | LAMBDA-170 | Inspector | Extended |
| Soviet Inspector Report | Tier 10 | LAMBDA-100 | Inspector | Enacted |
| Blackrod Assessment | Tier 14 | LAMBDA-151 | Analyst | Enacted |
| Signal Extraction | Tier 7 | LAMBDA-046 | Analyst | Embodied |
| Web Edit Detection | Tier 11 | LAMBDA-129 | Inspector | Embedded |
| Crystallization Sweep | Tier 15 | LAMBDA-170 | Inspector | Extended |
| Autoskill Latch | Tier 15 | LAMBDA-171 | Inspector | Extended |

**Source:** anomalon_kernel/agents_mcp/workflow/domain/primitives.py — WorkflowLambdaMapping

## Related Skills

| Skill | Relationship |
|-------|--------------|
| sprint-planning | Next step: feeds lessons into next plan |
| sprint-execution | Provides outcomes to review |
| sprint-devops-review | Precedes: DevOps audit feeds findings into retrospective |
| sprint-review | Initial approval before execution |
| **test-quality** | Review test quality metrics for the sprint |
| autoskill | MUST run during retrospective (Step 11). Blocking. Run before /improve-autoskill. |
| symmetry-hunter | Can audit family compliance during retrospective |
| blackrod | Reviews enforcement effectiveness |

**Family:** sprint-workflow (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_BASED, SELF_REFERENCE

Summary:

- All findings must cite specific sprint evidence (EVIDENCE_BASED)
- Check if retrospective process itself needs improvement (SELF_REFERENCE)
- Lessons learned must be actionable and assigned owners

## Sprint Cycle Complete

After retrospective, the sprint cycle is complete:

```
/sprint-planning → /sprint-review → /sprint-execution → /sprint-devops-review → /sprint-retrospective
       ↑                                                                                |
       └────────────────────────────────────────────────────────────────────────────────┘
```

To start the next sprint: `/sprint-planning {N+1}`
