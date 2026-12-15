---
name: subagent-driven-development
description: Fast iteration with two-stage review - dispatches fresh subagent per task with spec compliance check, then code quality review. Use for autonomous multi-step development with quality gates.
---

# Subagent-Driven Development

Execute implementation plans by dispatching fresh subagents for each task, with two-stage review ensuring both spec compliance and code quality.

## When to Use

- Executing a written implementation plan
- Multi-step feature development
- Autonomous coding sessions (1-2+ hours)
- When tasks are well-defined with clear success criteria

## Core Principle

**Fresh context per task.** Each subagent starts clean, receives only:

1. The specific task from the plan
2. Relevant file context
3. Success criteria

This prevents context pollution and ensures each task gets focused attention.

## The Two-Stage Review

Every task goes through two reviews before proceeding:

### Stage 1: Spec Compliance

> "Does this implementation match what the plan asked for?"

- Task requirements met?
- Files created/modified as specified?
- Tests written (if required)?
- Edge cases handled?

**If fails:** Return to implementing subagent with specific feedback.

### Stage 2: Code Quality

> "Is this implementation well-written?"

- Code follows project patterns?
- No obvious bugs or security issues?
- Appropriate error handling?
- Clean, readable code?

**If fails:** Return to implementing subagent with specific feedback.

Only after passing BOTH stages does the task complete.

## Workflow

```text
┌─────────────────────────────────────────────────────────────┐
│                    ORCHESTRATOR (You)                       │
│  - Owns the plan                                            │
│  - Dispatches subagents                                     │
│  - Reviews their work                                       │
│  - Decides when to proceed or retry                         │
└─────────────────────────────────────────────────────────────┘
                            │
                            ▼
┌─────────────────────────────────────────────────────────────┐
│                 FOR EACH TASK IN PLAN:                      │
│                                                             │
│   1. Extract task context (files, requirements)             │
│   2. Dispatch DEV SUBAGENT with task prompt                 │
│   3. Receive implementation                                 │
│   4. STAGE 1: Check spec compliance                         │
│      - Pass → Continue to Stage 2                           │
│      - Fail → Re-dispatch with feedback (max 2 retries)     │
│   5. STAGE 2: Check code quality                            │
│      - Pass → Commit and proceed to next task               │
│      - Fail → Re-dispatch with feedback (max 2 retries)     │
│   6. Update plan progress                                   │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

## Subagent Prompt Template

When dispatching a dev subagent, provide:

```markdown
## Task: [Task Name from Plan]

### Context
You are implementing task N of M in a larger plan.
Your job is ONLY this task - don't look ahead or behind.

### Requirements
[Copy exact requirements from plan]

### Files to Modify
- `path/to/file.py` - [what to do]
- `path/to/test.py` - [what tests to write]

### Success Criteria
- [ ] [Specific criterion 1]
- [ ] [Specific criterion 2]
- [ ] Tests pass
- [ ] No lint errors

### Constraints
- Follow existing patterns in codebase
- Don't modify files not listed above
- Ask for clarification if requirements are ambiguous

### When Done
Report what you did and what tests you added.
Do NOT proceed to any next steps.
```

## Review Checklists

### Stage 1: Spec Compliance

```text
□ All requirements from task addressed
□ Correct files modified (no extras, no missing)
□ Tests written for new functionality
□ Tests actually test the right thing
□ Edge cases from requirements handled
□ No scope creep (didn't add unrequested features)
```

### Stage 2: Code Quality

```text
□ Follows project coding patterns
□ Appropriate error handling
□ No obvious security issues
□ No hardcoded values that should be config
□ Readable variable/function names
□ No dead code or debug statements
□ Type hints (if project uses them)
□ Docstrings on public functions
```

## Handling Failures

### Retry Strategy

- **Max 2 retries per stage** before escalating to human
- Each retry gets specific, actionable feedback
- If still failing after retries, stop and report the blocker

### Feedback Format

```markdown
## Revision Needed

### What's Wrong
[Specific issue - not vague "code quality"]

### What to Fix
[Exact change needed]

### Example
[Show correct pattern if helpful]
```

## Progress Tracking

After each task, update progress:

```markdown
## Plan Progress

- [x] Task 1: Create user model ✅
- [x] Task 2: Add validation ✅
- [ ] Task 3: Create API endpoint ← IN PROGRESS
- [ ] Task 4: Add tests
- [ ] Task 5: Documentation
```

## When to Stop

Stop autonomous execution and check with human when:

1. **Blocker hit**: Task fails review 3 times
2. **Ambiguity**: Requirements unclear, multiple valid interpretations
3. **Scope question**: Task seems larger than described
4. **Checkpoint**: Every 3-5 tasks, summarize progress
5. **Architecture decision**: Something not covered by plan

## Example Session

```text
ORCHESTRATOR: Starting task 3/8: "Add user authentication endpoint"

[Dispatches dev subagent with task prompt]

DEV SUBAGENT: Done. Created POST /api/auth/login endpoint in
routes/auth.py, added tests in tests/test_auth.py.

ORCHESTRATOR [Stage 1 Review]:
- ✅ Endpoint created at correct path
- ✅ Returns JWT token as specified
- ❌ Missing rate limiting requirement from spec
→ Returning for revision

[Re-dispatches with feedback about rate limiting]

DEV SUBAGENT: Added rate limiting with slowapi. 5 requests/minute
per IP. Tests updated.

ORCHESTRATOR [Stage 1 Review]:
- ✅ All requirements met
→ Proceeding to Stage 2

ORCHESTRATOR [Stage 2 Review]:
- ✅ Follows existing route patterns
- ✅ Proper error handling
- ✅ No security issues
- ✅ Clean code
→ Task complete. Committing and proceeding.

Progress: 3/8 tasks complete
```

## Anti-Patterns

### ❌ Don't Do This

- Letting subagent see entire plan (context pollution)
- Skipping Stage 1 when code "looks good"
- Vague feedback ("make it better")
- Continuing when tests fail
- Doing 10 tasks without human checkpoint

### ✅ Do This

- Minimal, focused context per subagent
- Both stages for every task
- Specific, actionable feedback
- Stop on test failures
- Checkpoint every 3-5 tasks

## Known Orchestration Patterns

### Pattern: parallel-audit-then-synthesize

**Use case:** Content/curriculum review requiring coverage of multiple sections

**Structure:**
1. Spawn N agents (pedagogy or domain-expert type) with non-overlapping section assignments
2. Each agent produces structured JSON findings (scores, issues, proposals)
3. Main context consolidates all reports into synthesis
4. Write synthesis to `.intelligence/` directory

**Example invocation:**
```python
# Spawn 5 pedagogy agents in parallel (single message, multiple Task calls)
Task(subagent_type="pedagogy", prompt="Review sections 000.01-000.04...", run_in_background=True)
Task(subagent_type="pedagogy", prompt="Review sections 000.05-000.08...", run_in_background=True)
Task(subagent_type="pedagogy", prompt="Review sections 000.09-000.12...", run_in_background=True)
Task(subagent_type="pedagogy", prompt="Review sections 000.13-000.16...", run_in_background=True)
Task(subagent_type="pedagogy", prompt="Meta-synthesis + architecture...", run_in_background=True)

# Wait for completion, then consolidate
# Write to: anomalon_kernel/.intelligence/content/synthesis_report.json
```

**When to use:**
- Curriculum/lesson review (pedagogy agents)
- Codebase-wide audits (code-review agents)
- Documentation coverage checks
- Any task where N independent reviewers produce findings for consolidation

## Integration with Other Skills

- **writing-plans**: Creates the plan this skill executes
- **verification-loop**: Final verification after all tasks complete
- **systematic-debugging**: When a task reveals a bug
- **tdd-workflow**: Each subagent should follow TDD within their task

---

**Remember**: You are the orchestrator, not the implementer. Your job is to break work into focused chunks, dispatch agents with clear instructions, and verify their work meets standards. The quality gates are not optional - they're what makes autonomous execution reliable.
