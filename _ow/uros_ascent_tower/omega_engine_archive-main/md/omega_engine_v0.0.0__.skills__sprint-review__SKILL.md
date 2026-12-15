---
name: sprint-review
description: Sprint plan review and approval. Use after /sprint-planning to get Product Owner and Blackrod approval before execution. Triggers on "/sprint-review", "review sprint", "approve sprint".
---

--- yaml
anomalon:
  category: sprint-workflow
  uros_mapping: UROS-3
  families: [sprint-workflow]
  status: Crystallized
  invariance_level: Tier 11
  codex_ref: .codex/skill/sprint-workflow/sprint-review.codex
  lambda_id: LAMBDA-129
  sovereign_role: Inspector
  care_tradition: "No sprint proceeds without the Inspector's truth-value assignment."
  embodiment_anchor: "engine/substrate/anthropic_api"
---

# Sprint Review Workflow

This skill initiates the **sprint_review** workflow with Product Owner reviewing and Blackrod approving.

## When to Activate

Trigger on:
- After `/sprint-planning` completes
- When sprint plan needs PO/Blackrod approval
- Before `/sprint-execution` begins
- "review sprint", "approve sprint plan"

**AUTOMATIC TRIGGER (MANDATORY):**
Immediately after `/sprint-planning` completes and **before any sprint implementation work begins** (migrations, code, schemas), invoke `/sprint-review` automatically WITHOUT asking the user "what's next?". The sprint workflow is: planning → review → execution → retrospective. Never skip or prompt between these steps.

**Source:** Sprint 061 - explicit correction to always insert sprint review between planning and execution, and to follow this workflow consistently.

Do NOT activate:
- During sprint execution (use `/sprint-execution`)
- For retrospectives (use `/sprint-retrospective`)
- If no sprint plan exists

## Usage

```
/sprint-review             # Review current sprint
/sprint-review 014         # Review sprint 014 explicitly
```

## Pre-Review Gate: Already Committed?

Before starting sprint review, check if the sprint was already committed.
All Git/GitHub operations for agents MUST go through the `/github` (or `github-mgr`) skill — do not invoke `git` directly.

Use `/github` to inspect recent commits for the current repository and look for commit messages containing `sprint-{NNN}` (for example, `feat(sprint-{NNN}):` or `fix(sprint-{NNN}):`) in the last few commits.

If a `feat(sprint-{NNN}):` or `fix(sprint-{NNN}):` commit exists, skip review.
The sprint is already executed. Proceed to writing missing closure docs
(completion.md, retrospective.md) if needed.

**Source:** Sprint 113-0 session -- review ran for already-committed sprint

## Prerequisites

- Sprint plan exists at `.anomalon/sprints/{N}/sprint_{N}_plan.md`
- Quality gates defined at `.anomalon/sprints/{N}/quality_gates.md`
- `/sprint-planning` has completed

## Required Sprint Documents

### Stage: Planning (must exist before review)

**Directories:**
- `0_planning_documents/`
- `1_issues/`

**Files:**
- `backlog.md` (optional - ooutwire input)
- `kickoff.md`
- `quality_gates.md`
- `sprint_0NN_plan.md`

### Stage: Review (this skill creates)

**Files:**
- `review.md`

### Stage: Retrospective (sprint-retrospective creates)

**Files:**
- `completion.md`
- `retrospective.md`

---

## Workflow Overview

| Step | Duration | Agent | Deliverable |
|------|----------|-------|-------------|
| 1 | 10 min | product_owner | Requirements validation |
| 2 | 15 min | blackrod | Quality gate review |
| 3 | 10 min | scrum_master | Final approval |

## Instructions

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

### Step 2: Load Required Agents

```python
# Product Owner for requirements review
mcp__agents__get_agent_prompt(agent_name="product-owner")

# Blackrod for quality approval
mcp__agents__get_agent_prompt(agent_name="blackrod")

# Scrum Master for facilitation
mcp__agents__get_agent_prompt(agent_name="scrum")
```

### Step 3: Pre-Review Verification Gate (MANDATORY)

**CRITICAL - HARD BLOCK:** Before starting review, verify ALL planning documents exist.

```bash
# Pre-Review Verification Gate
SPRINT_DIR=".anomalon/sprints/{NNN}"
MISSING=""
test -f "$SPRINT_DIR/kickoff.md" || MISSING="$MISSING kickoff.md"
test -f "$SPRINT_DIR/quality_gates.md" || MISSING="$MISSING quality_gates.md"
test -f "$SPRINT_DIR/sprint_{NNN}_plan.md" || MISSING="$MISSING sprint_{NNN}_plan.md"

# Check 0_planning_documents exists and is not empty
if [ ! -d "$SPRINT_DIR/0_planning_documents" ]; then
  MISSING="$MISSING 0_planning_documents/(missing or empty)"
else
  CONTENTS=$(ls -A "$SPRINT_DIR/0_planning_documents")
  if [ -z "$CONTENTS" ]; then
    MISSING="$MISSING 0_planning_documents/(missing or empty)"
  fi
fi
if [ -n "$MISSING" ]; then
  echo "HARD BLOCK: Cannot review. Missing:$MISSING"
  echo "ACTION: Run /sprint-planning first to create required artifacts"
  exit 1
else
  echo "Pre-review verification PASSED. Proceeding with review."
fi
```

**Gate Logic:**

```
IF any required planning document is missing:
  STOP review immediately
  OUTPUT: "HARD BLOCK: Cannot review sprint {NNN}. Missing: [list]"
  OUTPUT: "ACTION: Run /sprint-planning {NNN} first"
  DO NOT write review.md
  EXIT

IF 0_planning_documents/ exists but is empty:
  STOP review immediately
  OUTPUT: "HARD BLOCK: 0_planning_documents/ is empty"
  OUTPUT: "Sprint planning did not create required artifacts"
  EXIT

IF all documents exist AND have content:
  PROCEED with review steps
```

**Error Messages:**

| Condition | Message |
|-----------|---------|
| Missing any planning doc | `HARD BLOCK: Cannot review sprint {NNN}. Missing: [list]`<br>`ACTION: Run /sprint-planning {NNN} first.` |
| Empty 0_planning_documents | `HARD BLOCK: 0_planning_documents/ is empty. Planning incomplete.` |
| All gates pass | `Pre-review verification PASSED. All planning documents verified.` |

**NO EXCEPTIONS:** Never write "Planning documents complete: PASS" without file existence verification.

**Source:** Sprint 087/087-0 documentation integrity audit 2026-01-31

### Step 4: Read Sprint Artifacts

```python
# Read the sprint plan
Read(file_path=f".anomalon/sprints/{sprint_number}/sprint_{sprint_number}_plan.md")

# Read quality gates
Read(file_path=f".anomalon/sprints/{sprint_number}/quality_gates.md")

# Read kickoff if available
Read(file_path=f".anomalon/sprints/{sprint_number}/kickoff.md")
```

### Step 5: Submit BLOB1 (Evaluation START)

```python
mcp__agents__submit_evaluation_start(
    start_client_request_id=str(uuid4()),
    sprint_id=int(sprint_number),
    agent_code="blackrod",
    task_code=f"SPRINT-{sprint_number}-REVIEW",
    predictions={
        "p_success": 0.85,
        "plan_will_be_approved": 0.80,
        "no_major_changes_required": 0.70,
        "quality_gates_adequate": 0.90
    }
)
# Save epistemic_state_id for BLOB2
```

### Step 6: Product Owner Review

Product Owner validates:

- [ ] Sprint goal aligns with business objectives
- [ ] Story priorities reflect value delivery
- [ ] Acceptance criteria are clear and testable
- [ ] Dependencies identified and manageable
- [ ] Capacity allocation is appropriate

**Decision Points:**
- APPROVED: Proceed to Soviet Inspector audit
- CHANGES REQUESTED: Return to `/sprint-planning` with feedback
- BLOCKED: Escalate to ooutwire

### Step 7: Soviet Inspector Audit (MANDATORY - BLOCKING)

**CRITICAL:** BEFORE Blackrod quality review, invoke test-quality on ALL test files.

```bash
# Run the Soviet Inspector on all tests
python scripts/test_quality_inspector.py tests/

# Or invoke via skill
/test-quality tests/
```

**Gate Logic:**

```python
# Run automated test quality audit
result = run_test_quality_inspector("tests/")

if result.exit_code == 1:  # VETO
    review_status = "BLOCKED"
    OUTPUT: "SPRINT REVIEW BLOCKED by test-quality inspector"
    OUTPUT: result.violations  # List of all findings
    STOP: "Do not proceed to Step 8"

if result.exit_code == 0:  # PASS
    OUTPUT: "Soviet Inspector: PASS - Test quality verified"
    PROCEED: "Continue to Step 8 (Blackrod Quality Review)"
```

**VETO Conditions (ANY triggers block):**

| Condition | Example | Action |
|-----------|---------|--------|
| Weak assertion | `assert count >= 1` | BLOCKED |
| Tautological | `assert True` | BLOCKED |
| Missing downgrade test | Migration without downgrade | BLOCKED |
| Unclaimed test | Docstring claim without test | BLOCKED |

**This step is NON-NEGOTIABLE. No sprint proceeds with bad tests.**

**Output Format:**

```
SPRINT REVIEW: Step 7 - Soviet Inspector Audit

Running: python scripts/test_quality_inspector.py tests/

Result: [PASS/VETO]
Files scanned: N
Violations: X

[If VETO:]
BLOCKED: Sprint review cannot proceed.
Fix these issues:
- tests/test_foo.py:42 - Weak assertion >= 1
- tests/test_bar.py:88 - Missing downgrade test

[If PASS:]
APPROVED: Test quality verified. Proceeding to Blackrod review.
```

**Source:** Sprint Workflow Quality Enforcement (Soviet Inspector Model)

### Step 7.5: Omega Truth Assignment Review (MANDATORY)

**CRITICAL:** After the Soviet Inspector passes, verify all story Lambdas have valid Omega truth values.

```python
from anomalon_kernel.engines.omega_assignment import OmegaAssigner

assigner = OmegaAssigner()
blocked_stories = []

for story in sprint_stories:
    if story.lambda_id:
        truth = assigner.assign_truth(story.lambda_id)
        if truth.value == "false":
            blocked_stories.append((story.id, story.lambda_id, truth))

if blocked_stories:
    OUTPUT: "REVIEW WARNING: Stories with FALSE Lambda truth values:"
    for sid, lid, tv in blocked_stories:
        OUTPUT: f"  {sid}: Lambda {lid} — confidence {tv.confidence}"
    OUTPUT: "These stories may need additional witnesses before execution."
```

**Source:** SAGA-004 Sprint 148 — OmegaAssigner engine

### Step 8: Blackrod Quality Review

Blackrod validates:

- [ ] Quality gates are defined and measurable
- [ ] Test requirements specified per story
- [ ] **Test quality standards enforced (see /test-quality)**
- [ ] Security considerations addressed
- [ ] Performance impact assessed (see planning skill)
- [ ] Tech debt tracked appropriately

**Quality Gate Checklist:**
```markdown
| Gate | Defined | Threshold | Status |
|------|---------|-----------|--------|
| Ruff lint | [y/n] | 0 errors | |
| mypy | [y/n] | 0 errors | |
| pytest | [y/n] | All pass | |
| Coverage | [y/n] | >= X% | |
| Security | [y/n] | 0 HIGH/CRITICAL | |
| **Test quality** | [y/n] | 0 weak assertions | |
```

**Test Quality Review (MANDATORY):**

| Check | Status |
|-------|--------|
| No weak assertions (`>= 1`, `>= 0`, `assert True`) | PASS/FAIL |
| All docstring claims have corresponding tests | PASS/FAIL |
| Migration tests include upgrade AND downgrade | PASS/FAIL |
| Type annotations properly guarded | PASS/FAIL |

Run `/test-quality` on all new test files before approval.

**Decision Points:**
- APPROVED: Proceed to final approval
- CHANGES REQUIRED: Quality gates need strengthening
- BLOCKED: Critical quality concerns

### Step 8.5: Crystallization Score Check (INFORMATIONAL)

During Blackrod quality review, compute the sprint's crystallization score:

```python
from anomalon_kernel.engines.crystallization_watchdog import CrystallizationWatchdog

watchdog = CrystallizationWatchdog()
scan = watchdog.run_cycle()

crystallization_score = scan.lifts_succeeded / max(scan.candidates_found, 1)

OUTPUT: f"Sprint Crystallization Score: {crystallization_score:.2f}"
OUTPUT: f"  Candidates: {scan.candidates_found}"
OUTPUT: f"  Lifts Succeeded: {scan.lifts_succeeded}"

if crystallization_score < 0.50:
    OUTPUT: "WARNING: Low crystallization score. Sprint may produce Goo artifacts."
elif crystallization_score >= 0.85:
    OUTPUT: "CRYSTALLIZED: Sprint artifacts meet crystallization threshold."
```

**Source:** SAGA-004 Sprint 149 — CrystallizationWatchdog engine

### Step 9: Scrum Master Final Approval

Scrum Master confirms:

- [ ] Team capacity matches story points
- [ ] Timeline is realistic
- [ ] All blockers addressed
- [ ] Kickoff meeting can proceed

### Step 10: Submit BLOB2 (Evaluation END)

```python
mcp__agents__submit_evaluation_end(
    end_client_request_id=str(uuid4()),
    epistemic_state_id=<from_blob1>,
    agent_code="blackrod",
    actuals={
        "actual": 1,  # or 0 if rejected
        "plan_approved": True,
        "changes_requested": 0,
        "quality_gates_adequate": True
    },
    outcome={"status": "approved"}  # or "changes_requested" or "blocked"
)
```

### Step 11: Document Review Outcome

**CRITICAL — Evidence path required:** For every completed ticket, you MUST record an **Evidence path** (file under `.anomalon/evidence/`). No path = No credit; do not list the story as DONE without a path.

Create or update `.anomalon/sprints/{N}/review.md`:

```markdown
# Sprint {N} Review

**Date:** YYYY-MM-DD
**Status:** APPROVED / CHANGES_REQUESTED / BLOCKED

## Product Owner Review

- Business alignment: [PASS/FAIL]
- Priority validation: [PASS/FAIL]
- Notes: [feedback]

## Blackrod Quality Review

- Quality gates: [PASS/FAIL]
- Test coverage: [PASS/FAIL]
- Security review: [PASS/FAIL]
- Notes: [feedback]

## Demo / Witness Artifacts

Do not accept text-only demo output ("It works"). Each completed ticket must have an Evidence path. No path = No credit.

| Ticket | Status | Evidence path (required for DONE) |
|--------|--------|-----------------------------------|
| STORY-{N}-001 | DONE | .anomalon/evidence/sprint-{N}/STORY-{N}-001_test_report.txt |
| STORY-{N}-002 | DONE | .anomalon/evidence/sprint-{N}/STORY-{N}-002_screenshot_sha256.txt |
| ... | ... | ... |

(If planning-only sprint with no demo artifacts, document explicit exception and approval.)

## Scrum Master Approval

- Capacity check: [PASS/FAIL]
- Timeline check: [PASS/FAIL]
- Final status: [APPROVED/BLOCKED]

## Next Steps

[Action items if changes requested, or proceed to execution]
```

### Step 12: Handoff

**If APPROVED:**
```
SPRINT_REVIEW COMPLETE

Sprint {N} has been APPROVED.

Artifacts:
- .anomalon/sprints/{N}/review.md

NEXT: Run /sprint-execution to begin sprint
```

**If CHANGES REQUESTED:**
```
SPRINT_REVIEW CHANGES REQUESTED

Sprint {N} requires revisions:
- [List of required changes]

NEXT: Update sprint plan, then run /sprint-review again
```

**If BLOCKED:**
```
SPRINT_REVIEW BLOCKED

Sprint {N} has critical issues:
- [List of blocking issues]

NEXT: Escalate to ooutwire, resolve blockers, then restart planning
```

## Post-Approval Tracking (MANDATORY)

After sprint review approval, the sprint enters "APPROVED_PENDING_EXECUTION" state.

**Handoff checklist:**
1. Document approval in review.md with status: APPROVED
2. Check for orphaned sprints before user proceeds (see below)
3. Inform user: "Sprint {N} approved. Run `/sprint-execution {N}` to begin."

**Orphan Sprint Check:**
Before approving a new sprint, check for approved-but-not-executed sprints:

```bash
# Check for sprints with review.md (APPROVED) but no completion.md
for dir in .anomalon/sprints/*/; do
  if [[ -f "$dir/review.md" ]] && [[ ! -f "$dir/completion.md" ]]; then
    grep -l "Status.*APPROVED" "$dir/review.md" 2>/dev/null && echo "ORPHAN: $dir"
  fi
done
```

If orphans found, **mention briefly in review findings** but do NOT
escalate to blocking options or repeated next-step suggestions.
Report orphans once in the review document, then move on.

```
NOTE: [N] orphaned sprints detected ([list]). Tracked for future disposition.
```

Do NOT offer "disposition orphaned sprints" as a next-step option unless
the user specifically asks about orphans.

**Source:** Sprint 055-0 discovered as orphan during Sprint 056 retrospective.
Updated Sprint 113-0 session -- user directive "Ignore orphans"

## Review Criteria

### Stories Must Have

| Criterion | Required |
|-----------|----------|
| User story format | Yes |
| Acceptance criteria | Yes |
| Test requirements | Yes |
| Point estimate | Yes |
| Technical notes | Recommended |

### Quality Gates Must Define

| Gate | Required |
|------|----------|
| Lint check | Yes |
| Type check | Yes |
| Unit tests | Yes |
| Coverage threshold | Yes |
| Security scan | Yes (for backend changes) |

## UROS Tier Mapping

| Sprint Phase | UROS Tier | CODEX Lambda | Sovereign Role | 4E Mode |
|-------------|-----------|-------------|---------------|---------|
| Sprint Review | Tier 11 | LAMBDA-129 | Inspector | Enacted |
| Product Owner Review | Tier 11 | LAMBDA-129 | Inspector | Embedded |
| Blackrod Quality Review | Tier 14 | LAMBDA-151 | Analyst | Extended |
| Soviet Inspector | Tier 10 | LAMBDA-100 | Inspector | Enacted |
| Scrum Master Approval | Tier 7 | LAMBDA-046 | Analyst | Embodied |

**Source:** anomalon_kernel/agents_mcp/workflow/domain/primitives.py — WorkflowLambdaMapping

## Related Skills

| Skill | Relationship |
|-------|-------------|
| sprint-planning | Precedes: provides plan to review |
| sprint-execution | Follows: executes after approval |
| sprint-retrospective | Follows execution: reviews outcomes |
| blackrod | Co-reviewer: enforces quality gates |
| **test-quality** | MANDATORY: validates test assertions before approval |

**Family:** sprint-workflow (see [family_registry.md](../_shared/family_registry.md))

## Witness Artifact and Review Constraint (MANDATORY)

**Witness Artifact** = one of: Log file, Screenshot hash file, or Test report — stored under `.anomalon/evidence/` and referenced by **file path**.

**Demo step — no text-only credit:**
- Reject demo output that is **only** text (e.g. "It works"). Such output is not verifiable and is treated as assertion, not evidence.
- For each completed ticket or demo outcome, require at least one **Witness Artifact path** under `.anomalon/evidence/`, or an explicit approved exception (e.g. "Planning-only sprint; no demo artifacts" with Product Owner/Blackrod note).

**Review Constraint:** A story **cannot be CLOSED** (marked DONE for review/credit) unless a Witness Artifact exists at a stated path in `.anomalon/evidence/`. **No path = No credit.**

In `review.md`, every completed ticket must list an **Evidence path** (file path under `.anomalon/evidence/`). Missing path → story not counted as completed.

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED, EVIDENCE_BASED, EVIDENCE_PATH_REQUIRED

Summary:
- Sprint cannot proceed without explicit approval (APPROVAL_REQUIRED)
- Review decisions must cite specific evidence from artifacts (EVIDENCE_BASED)
- Every completed ticket in review must have a file path under `.anomalon/evidence/` (EVIDENCE_PATH_REQUIRED). No path = No credit.

## Example Session

```
User: /sprint-review 051

Claude: I'll review Sprint 051 for approval.

Loading agents: Product Owner, Blackrod, Scrum Master...

## Sprint 051 Review

Reading sprint artifacts...
- .anomalon/sprints/051/sprint_051_plan.md
- .anomalon/sprints/051/quality_gates.md

### Product Owner Review

Reviewing 9 stories totaling 21 points...

- [x] Sprint goal aligns with skill ecosystem standardization
- [x] Story priorities reflect cleanup before new features
- [x] Acceptance criteria are clear and testable
- [x] No external dependencies
- [x] Capacity appropriate for documentation sprint

Status: APPROVED

### Blackrod Quality Review

Reviewing quality gates...

| Gate | Defined | Status |
|------|---------|--------|
| YAML validation | Yes | PASS |
| Markdown lint | Yes | PASS |
| Skill loading | Yes | PASS |

- [x] Quality gates are measurable
- [x] Test requirements appropriate (documentation sprint)
- [x] No security-critical changes

Status: APPROVED

### Scrum Master Approval

- [x] Capacity matches points (21 pts, documentation focused)
- [x] Timeline realistic (5 days)
- [x] No blockers identified

Status: APPROVED

---

SPRINT_REVIEW COMPLETE

Sprint 051 has been APPROVED.

NEXT: Run /sprint-execution to begin sprint
```
