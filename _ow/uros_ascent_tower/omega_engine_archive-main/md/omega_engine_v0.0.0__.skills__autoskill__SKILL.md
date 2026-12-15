---
name: autoskill
description: Analyze coding sessions to extract durable preferences from corrections and approvals, then propose targeted updates to Skills that were active during the session.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: meta
  uros_mapping: UROS-7
  families: [meta]
  status: Goo
  invariance_level: Tier 7
  codex_ref: tiers/t07_computational
```

# Autoskill - Learn From Session

## Core Principle

> **Skills should evolve from observed corrections, not assumed best practices.**
> Every skill update must trace to specific evidence from the session.

## When to Activate

Trigger on explicit requests:

- "autoskill", "learn from this session", "update skills from these corrections"
- "remember this pattern", "make sure you do X next time"

**Proactive activation** (lower threshold for capture):

- When 2+ tool rejections occur in a session → suggest autoskill
- When same error pattern occurs twice → suggest autoskill
- When user provides explicit convention ("we always...", "never do...") → suggest autoskill

**Proactive suggestion**: When the stop hook fires and corrections were detected
in the session, include "Run /autoskill to capture learnings" as an option in
AskUserQuestion. This increases usage without forcing activation.

**PR fix sessions count as corrections** (stop hook expansion):

The stop hook must also detect sessions where automated reviewer feedback was
addressed, even if the *user* never corrected you directly:

```
IF session actions include ANY of:
  - Reading PR comments (gh pr view, gh api pulls/*/comments)
  - Fixing issues flagged by code-quality bots or Copilot
  - Committing with "fix:" prefix addressing review feedback
  - Resolving CI check failures (CodeQL, lint, type errors)
THEN:
  CLASSIFY session as "contains automated reviewer corrections"
  TREAT as correction signal for stop hook purposes
  SUGGEST: "/autoskill to capture PR review patterns"
```

**Why:** PR #118 session (Sprint 112) fixed unused imports flagged by a
code-quality bot. The stop hook reported "no corrections detected" because no
*user* corrected the agent. But automated reviewer feedback IS a correction
signal -- it identifies patterns that should become skill knowledge.

**Source:** Sprint 112 improve-autoskill analysis (20% PR fix capture rate)

Do NOT activate for one-off corrections or when the user declines skill modifications.

## Signal Detection

## Analysis Workflow (New)

### 1. Pre-Analysis Scan (MANDATORY)

Before analyzing session signals, always run:

1. Uncaptured web edits scan:
   `git log --oneline --since="7 days ago" --grep="Update.*SKILL.md" --all`
2. Recent fix/refactor commits touching skills:
   `git log --oneline --since="7 days ago" --grep="fix:\|refactor:" -- ".claude/skills/"`

Include any uncaptured learnings from these scans in the autoskill report
under a "Pre-Analysis Findings" section.

### 2. Signal Detection

Scan the session for:

**Corrections** (highest value)

- "No, use X instead of Y"
- "We always do it this way"
- "Don't do X in this codebase"
- "Actually, X should be Y"
- "That's not how we do it here"
- "The convention is X"
- "We prefer X over Y"
- "Next time, do X"
- "That's wrong"
- "Not like that"
- "Standard practice is..."
- "The team uses X"
- "That won't work here because..."

**Agent Review Findings** (high value)

- Findings from subagents during audit/review tasks
- **Out-of-Scope Findings**: If findings are deemed "out of scope" for the current task but generalize (e.g., "Use .unwrap_err() not .error"), CAPTURE THEM anyway.
  - Mark as "deferred finding"
  - Include in "Deferred Findings" subsection of report
  - Propose low-confidence skill update
- **Bug patterns**: Recurrent bugs found by agents (e.g. 501 broken imports)

**Passive Rejection Patterns** (high value - implicit corrections)

- User provides alternative solution after your output
- User edits your output before using it
- User retries with different parameters
- User reverts or undoes your changes
- Silent correction: user implements differently than proposed

When passive rejection detected, encode as:

```
Passive rejection: [what you proposed]
User action: [what they did instead]
Implied preference: [extracted rule]
Confidence: [HIGH if repeated, MEDIUM if single]
```

**Proactive Triggers** (expand detection surface)

- After MCP tool errors → suggest autoskill to capture pattern
- After CI failures → suggest autoskill to capture fix
- After 3+ similar changes → suggest autoskill to abstract pattern

**Repeated patterns** (high value)

- Same feedback given 2+ times
- Consistent naming/structure choices across multiple files

**Approvals** (supporting evidence)

- "Yes, that's right"
- "Perfect, keep doing it this way"

**Tool Rejections** (high value - user explicitly blocked action)

- User rejects a tool call (chmod, git branch -D, force push, etc.)
- Command blocked by permission system
- User says "no" or "don't do that" to proposed action

Tool rejections indicate strong user preferences. Always capture:

```
Tool rejected: [tool name and parameters]
User reason: [if provided]
Alternative: [what to do instead]
```

**Error Patterns** (critical for preventing recurrence)

- BLOB submission format errors (UUID format, required fields)
- API/tool parameter mismatches
- Database constraint violations
- Migration sequencing errors
- Agent lookup failures (MCP caching)

When errors occur, encode them as:

```
Error: [exact error message or key phrase]
Root cause: [what was wrong]
Fix: [correct approach]
Prevention: [what to check/do first]
```

**CLAUDE.md Edits** (high value - learnings going to wrong place)

- If CLAUDE.md was edited during session with learning content
- Check if the learning belongs in a skill instead
- Pattern: Section added like "X Guidelines" or "Y Best Practices"
- Propagate to relevant skill or propose new skill

**Workflow State Gaps** (high value - process dropped)

- Approved sprints not executed
- Planned work not reviewed
- Completed work without retrospective
- Any workflow step with successor that wasn't invoked

When workflow gaps detected, encode as:

```
Workflow gap: [workflow name]
State: [stuck state, e.g., "approved but not executed"]
Duration: [how long in stuck state]
Resolution: [what should happen next]
```

**Source:** Sprint 055-0 orphaned for days without detection (Sprint 056 session)

**PR Review Feedback** (high value - automated review signals)

- Copilot code review suggestions that require fixes
- CI/linter feedback that triggers manual corrections
- GitHub security alerts requiring code changes
- Any automated reviewer flagging issues

Automated reviewers catch patterns that should become skill knowledge. Capture:

```
PR Review: [reviewer type - Copilot/CI/Security/Dependabot]
Issue: [what was flagged]
Resolution: [how it was fixed]
Pattern: [generalizable rule if any]
```

**Source:** Sprint 056 session - Copilot caught count mismatch, type annotation (`any` → `Any`), sprint reference

**Detection trigger**: When committing changes that reference "Copilot", "review suggestions",
or "PR feedback" in the commit message, IMMEDIATELY suggest /autoskill before commit.

```
IF commit_message contains ("Copilot" OR "review suggestion" OR "PR feedback"):
  PROMPT: "This commit contains automated review feedback. Run /autoskill first? [y/n]"
```

**Why:** Copilot feedback commits (e.g., `d1da3966`) often modify skills without autoskill
capture. This detection ensures automated reviewer feedback enters the learning loop.

**Source:** Sprint 058 improve-autoskill analysis (40% PR feedback capture rate)

**Git State Errors** (high value - operations appear to fail)

- Working directory doesn't match expected branch
- Commit made but changes "missing" (branch mismatch)
- Files staged to wrong branch
- Operations succeed but appear to fail due to branch context
- `git ls-files` shows different state than `ls` command

When git state confusion detected, encode as:

```
Git state error: [symptom, e.g., "archived files still appear in directory"]
Root cause: [actual git state vs expected, e.g., "on branch X, committed to branch Y"]
Fix: [correct sequence, e.g., "git checkout main to see committed changes"]
Prevention: [verification step, e.g., "run git branch --show-current before investigating"]
```

**Source:** Sprint 055-0/056-0 session - archival appeared incomplete due to branch mismatch

**Workflow Order Violations** (high value - process steps out of sequence)

- Implementation before planning docs exist
- Code changes before kickoff.md/quality_gates.md created
- Merge before tests pass
- Commit before lint/format clean

When workflow order violation detected, encode as:

```
Workflow order violation: [what happened]
Expected order: [correct sequence]
Actual order: [what occurred]
Skill to update: [which skill needs enforcement added]
```

**Source:** Sprint 056 - implementation started before kickoff.md and quality_gates.md created

**MCP Tool Errors** (high value - tool infrastructure failures)

- MCP tool calls returning error codes
- ErrorCode enum values: PARSE_ERROR, INVALID_REQUEST, METHOD_NOT_FOUND,
  INVALID_PARAMS, INTERNAL_ERROR, NOT_FOUND_AGENT, AGENT_NOT_LOADED, etc.
- Tool timeout or connection failures
- Missing required parameters in tool calls
- Authorization/permission errors from MCP tools

When MCP errors occur, encode as:

```
MCP Error: [tool name, error code]
Error message: [exact message]
Root cause: [why the call failed]
Fix: [correct usage]
Prevention: [validation to add before call]
```

**Expected impact on capture rate:** +10-15%

**Database Existence Check** (high value - infrastructure failures)

- Connection fails with "database does not exist"
- Database was renamed, merged, or dropped
- Schema migrations target wrong database
- Alembic ini pointing to deprecated database

When database not found, encode as:

```
DB Error: database "[name]" does not exist
Root cause: [DB merged/dropped/renamed]
Current location: [where data lives now]
Fix: [correct connection string]
Prevention: List databases via pg_database before operations
```

Detection trigger: When connection fails with "does not exist":

```
IF error contains "does not exist":
  PROMPT: "Database not found. Run `SELECT datname FROM pg_database` to list available DBs."
```

**Source:** Sprint 104 - pipelines DB was merged into orchestration

**Linter/Formatter Feedback** (high value - code quality violations)

- ruff lint errors requiring manual intervention
- mypy type errors that needed fixing
- ESLint/Prettier errors in frontend code
- Pre-commit hook failures with specific rule violations
- Format errors that blocked commit

When linter errors occur, encode as:

```
Linter: [tool - ruff/mypy/eslint]
Rule: [rule code, e.g., E501, W503]
Error: [description]
Fix applied: [how it was resolved]
Prevention: [skill to update with pattern]
```

**Expected impact on capture rate:** +8-12%

**Build/CI Failures** (high value - integration test feedback)

- pytest failures indicating code issues
- Coverage threshold failures
- GitHub Actions workflow failures
- Build compilation errors
- Type checking failures in CI

When build/CI errors occur, encode as:

```
CI Failure: [job name - pytest/build/lint]
Error: [failure description]
Root cause: [what code change caused it]
Resolution: [fix applied]
Skill to update: [if pattern should be captured]
```

**Expected impact on capture rate:** +5-8%

**Rust/Cargo Compilation Errors** (high value - systems language patterns)

- `cargo check` or `cargo build` failures
- Error codes: E0276 (trait bound mismatch), E0310 (lifetime bounds), E0599 (method not found)
- Lifetime/ownership errors requiring architectural changes
- Trait impl bound conflicts requiring workarounds

When Rust compilation errors are fixed, encode as:

```
Rust Error: [error code, e.g. E0276]
Pattern: [what was wrong]
Root cause: [why Rust doesn't allow this]
Fix: [architectural solution]
Prevention: [pattern to remember]
```

**Architectural patterns worth capturing:**

- Trait impls requiring bounds not in trait definition → use standalone functions
- Box<dyn Fn> with generics → add 'static bounds
- Recursive closures → Fn + Clone instead of FnMut

**Expected impact on capture rate:** +10-15%

**Source:** Sprint 2026-02-15 improve-autoskill analysis (10% Rust capture rate)

**Type Checking Failures** (medium value - type safety violations)

- mypy errors in strict mode
- Missing type annotations flagged by CI
- Generic type mismatches
- Protocol/ABC compliance failures

When type errors occur, encode as:

```
Type error: [file:line]
Expected: [expected type]
Got: [actual type or annotation issue]
Fix: [correct annotation or cast]
```

**Expected impact on capture rate:** +3-5%

**Security Scan Findings** (medium value - security patterns)

- bandit security warnings
- pip-audit vulnerability alerts
- npm audit findings
- SAST tool warnings
- Hardcoded secrets detected

When security issues found, encode as:

```
Security: [scanner - bandit/pip-audit/npm audit]
Severity: [HIGH/MEDIUM/LOW]
Finding: [vulnerability description]
Fix: [remediation applied]
Prevention: [pattern to add to skill]
```

**Expected impact on capture rate:** +2-3%

**Debug Statement Remnants** (medium value - code hygiene)

- `console.log` statements left in JS/TS files after editing
- `print()` debug statements left in Python files
- Commented-out debug code
- Temporary test data or hardcoded values

When debug remnants are flagged (by user or self-check), encode as:

```
Debug remnant: [file:line]
Type: [console.log/print/commented code]
Context: [why it was there]
Fix: [remove or convert to proper logging]
Prevention: [add to post-edit checklist]
```

**Source:** check-console-log.js hook pattern
**Expected impact on capture rate:** +2-4%

**Session Continuity Gaps** (medium value - context preservation)

- New session started without checking for previous context
- Relevant learned skills not loaded
- Package manager preferences not detected
- Previous session state not referenced

When session continuity gap detected, encode as:

```
Session gap: [what was missed]
Available context: [what could have been loaded]
Fix: [how to recover/use existing context]
Prevention: [session-start checklist]
```

**Source:** session-start.js hook pattern
**Expected impact on capture rate:** +1-2%

**Compaction State Loss** (medium value - context preservation)

- Important context lost during auto-compaction
- User had to re-explain something post-compaction
- Work in progress lost to compaction
- Key decisions not preserved through compaction

When compaction caused issues, encode as:

```
Compaction loss: [what was lost]
Impact: [what had to be re-done]
Prevention: [what should have been persisted first]
Skill to update: [strategic-compact or relevant skill]
```

**Source:** pre-compact.js hook pattern
**Expected impact on capture rate:** +1-2%

**Database Constraint Violations** (medium value - schema enforcement)

- IntegrityError from unique/FK violations
- NOT NULL constraint failures
- Check constraint violations
- Schema migration failures

When constraint violations occur, encode as:

```
DB Constraint: [constraint type - FK/UNIQUE/CHECK]
Table: [table name]
Error: [exact constraint name or message]
Root cause: [data or code issue]
Fix: [resolution]
```

**Expected impact on capture rate:** +3-5%

**Agent/Skill Invocation Failures** (medium value - meta-system errors)

- NOT_FOUND_AGENT from MCP agent lookup
- Skill file not found errors
- Agent prompt retrieval failures
- MCP server connection/caching issues

When agent/skill invocation fails, encode as:

```
Invocation failure: [agent or skill name]
Error type: [NOT_FOUND/LOAD_FAILED/CACHE_STALE]
Resolution: [what fixed it]
Prevention: [validation or refresh pattern]
```

**Expected impact on capture rate:** +2-4%

**Agent Capability Matrix Enrichment** (high value - agent capability augmentation)

When session enhances agent prompts with structured capability matrices:

- Agent files receive new "Comprehensive [Domain] Skill Matrix" section
- Agent files receive "Activation Protocol" or engagement workflow
- Agent files map capabilities to Anomalon Lambda Hierarchy tiers
- Pattern: Tier-organized skill enumeration with cross-references (Tier 1-3, 5-6, 8b, etc.)

When agent capability matrix enhancement detected, encode as:

```
Agent enhancement: [agent_name]
Enhancement type: [capability_matrix | skill_mapping | tier_alignment]
Sections added: [list of new sections]
Tier coverage: [which tiers covered - e.g., Tier 1-3, 5-6, 8b]
Skills added: [count of capabilities enumerated]
Pattern: [description of enhancement structure]
Reusable: [y/n -- can this pattern apply to other domain expert agents?]
```

**Example signals:**
- Agent received "Comprehensive Physics Skill Matrix" + "Activation Protocol"
- Agent received tier-to-lambda mappings for 35+ physics skills
- Agent received "Comprehensive Mathematics Skill Matrix" + Bourbaki tradition section
- Agent received "Formally Verified Mathematics (Lean/Mathlib)" capabilities

**Action:** When detected:
1. If pattern is novel: flag for future agent enhancement templates
2. If 2+ agents receive same enhancement: propose applying to other domain experts (chemistry-prof, cs-prof, linguistics-prof)
3. If enhancement is replicable: encode as architectural pattern

**Expected impact on capture rate:** +3-5% (agent enhancement sessions appear in ~25-30% of capability-expansion sprints)

**Multi-Agent Orchestration Patterns** (high value - swarm intelligence)

- Detection of parallel subagent execution
- Scale-based classification of orchestration complexity
- Integration verification patterns

**Scale thresholds:**

- **3-5 agents**: `parallel-task` (Small)
  - Simple parallelization of independent tasks
- **6-9 agents**: `parallel-implementation` (Medium)
  - Coordinated implementation of related components
- **10+ agents**: `parallel-implementation-manifold` (Large)
  - Full system synthesis, often with shared-file coordination
  - Requires explicit manifests and tier-based role assignments

When orchestration patterns detected, encode as:

```
Orchestration: [type - task/implementation/manifold]
Agents: [count]
Pattern: [description]
Outcome: [success/failure]
Skill to update: [master-orchestrator or relevant domain skill]
```

**Expected impact on capture rate:** +2-3%

**LLM Hallucination Patterns** (high value - tiered inference / migration / codegen)

When an LLM (e.g. local model, tiered pipeline, or codegen step) produces output that was then corrected because it was wrong:

- Phantom API: identifiers or functions not in the target runtime (e.g. invented PG variable like `TG_TRIGGESTRIGID`, invented function `pg_trigger_active()`).
- Syntax bleed: syntax from a different dialect leaking through (e.g. T-SQL `ROLLBACK TRANSACTION` or `TABLE(...)` in DECLARE in PostgreSQL context).
- Semantic error: wrong type or operator for the target (e.g. `RETURNS void` for a result-set function, `+` instead of `||` for string concat in PG).

When hallucination was detected and fixed, encode as:

```
LLM Hallucination: [phantom_api | syntax_bleed | semantic_error]
Source model: [model that produced the output, e.g. llama3.1:8b]
Pattern: [the specific wrong pattern]
Correction: [what it should be]
Context: [migration / codegen / tiered inference]
```

**Autoskill action:** Propose addition to a hallucination registry or skill (e.g. postgresql, alembic-migration) so Tier 0 / deterministic checks can catch this pattern next time.

**Expected impact on capture rate:** +10-15% for migration and tiered-inference sessions.

**Source:** Sprint 132 improve-autoskill analysis (6/12 signals in one session were hallucinations; 0% caught before this signal type).

### Signal: LLM Hallucination Pattern (`llm_hallucination_pattern`)

**Priority:** HIGH (+10-15% expected capture-rate lift)
**Detection:** During session analysis, flag instances where:

- Claude generated code referencing non-existent APIs, functions, or modules
- Claude asserted facts about the codebase that contradicted actual file contents
- Claude produced import statements for packages not in requirements
- Claude referenced file paths that don't exist
- Claude claimed a test passed when it actually failed
- Claude generated duplicate code that already exists elsewhere

**Action:** When detected, propose a skill update that:

1. Adds the correct API/function/module reference to the relevant skill
2. Documents the hallucination pattern for future avoidance
3. If the hallucination is recurrent (same type 3+ times), escalate to improve-autoskill

**Evidence Required:** Diff between Claude's claim and actual codebase state

**Source:** Sprint 138 improve-autoskill P1 recommendation (IAK-001), implemented Sprint 200.

### Signal: Structural Compliance Regression (`structural_compliance_regression`)

**Priority:** MEDIUM (+5-8% expected capture-rate lift)
**Detection:** During session analysis, flag instances where:

- A file lost its Rule 002 header (header removed or corrupted)
- Rule 003 S=142 Adjunction Format blocks were replaced with non-compliant fences
- A file's status was demoted without documented evidence
- Compliance percentage dropped between sprint start and sprint end for any rule

**Action:** When detected:

1. Flag the regression in the session report
2. Propose a skill update documenting the compliance requirement
3. If regression affects > 5 files, escalate to sentinel

**Evidence Required:** Before/after compliance metrics from rules_registry scan

**Source:** Sprint 138 Sovereign Trace audit recommendation, implemented Sprint 200.

### Signal: Structural Compliance (`structural_compliance`)

**Priority:** HIGH (+8-12% expected capture-rate lift)
**Detection:** During session analysis, flag instances where:

- A Python file is created or modified without a Rule 002 header (triple-quote YAML block at line 1)
- A Python file has a malformed Rule 002 header (missing required fields: title, file_name, file_location, status, invariance_level, logic_system, substrate)
- A Markdown file is missing an Anomalon Sovereign Header (Rule 009) when in `.anomalon/skills/` or `.claude/skills/`
- A stub module violates the Stub Contract (Rule 008) by lacking a Rule 002 header
- `__future__` imports or other code appears before the Rule 002 header in a Python file

**Rule 002 Header Format (reference):**

```python
\"\"\"
--- yaml
title: <unique_slug>
file_name: <actual_filename>
file_location: <absolute_path_from_home>
status: <Goo | Mature | Crystallized>
invariance_level: <Tier 0 - Tier 10>
logic_system: <Subobject Classifier (Omega) | Topos | etc.>
substrate: <Python | PyTorch | Git-Hook>
---
\"\"\"
```

**Required fields:** `title`, `file_name`, `file_location`, `status`, `invariance_level`, `logic_system`, `substrate`

**Detection trigger:** When a Python file is edited or created during a session:

```
IF file extension == ".py":
  READ first 15 lines of file
  IF NOT starts with triple-quote YAML block ('\"\"\"' + '\n--- yaml'):
    FLAG: "Rule 002 header missing in {filepath}"
    CLASSIFY as structural_compliance signal
  ELSE:
    PARSE header fields
    FOR each required_field IN [title, file_name, file_location, status, invariance_level, logic_system, substrate]:
      IF required_field NOT present in header:
        FLAG: "Rule 002 header incomplete in {filepath} -- missing {required_field}"
        CLASSIFY as structural_compliance signal
```

When structural compliance violation detected, encode as:

```
Structural compliance: [Rule 002 | Rule 008 | Rule 009]
File: [filepath]
Issue: [missing header | malformed header | missing field]
Missing fields: [list of missing required fields, if applicable]
Fix: [add header | correct header format]
Prevention: [check Rule 002 compliance before committing Python files]
```

**Action:** When detected:

1. Flag the non-compliant file in the session report
2. Propose adding/fixing the Rule 002 header with correct field values
3. If 3+ files lack headers in a single session, escalate to sentinel
4. Update the relevant skill (if file is in a skill directory) to note the compliance requirement

**Differentiation from `structural_compliance_regression`:**

- `structural_compliance`: Proactive -- detects missing/malformed headers during the current session
- `structural_compliance_regression`: Reactive -- detects compliance percentage drops between sprint boundaries

**Evidence Required:** File path and first 15 lines showing missing or malformed header

**Skill File Structural Compliance Extension** (high value - governance for SKILL.md files)

Extended structural compliance detection for **SKILL.md files** in skill directories:

When session creates or modifies SKILL.md files (.claude/skills/*/SKILL.md or .anomalon/skills/*/SKILL.md):

1. **Check file structure compliance:**
   - All SKILL.md files must have sovereign header block (lines 1-15, markdown `---`)
   - Header must include: `name`, `description` (basic metadata)
   - Anomalon metadata section required (yaml block with `category`, `uros_mapping`, `families`, `status`, `invariance_level`, `codex_ref`)

2. **Detection trigger:**
```
IF file matches pattern "*/SKILL.md" OR "*/skill.md":
  IF created_or_modified_in_session:
    READ first 20 lines
    IF lacks sovereign header (--- or yaml block):
      FLAG: "Skill file missing sovereign header"
      CLASSIFY as structural_compliance
    ELSE:
      PARSE header for required fields
      FOR each field IN [name, description, category, status]:
        IF field NOT present:
          FLAG: "SKILL.md header incomplete -- missing {field}"
          CLASSIFY as structural_compliance
```

3. **Encode as:**
```
Skill compliance: [skill_name]
File: [path]
Issue: [missing_header | malformed_header | incomplete_fields]
Missing fields: [list if applicable]
Severity: [CRITICAL | WARNING]
Fix: [add header | complete header]
Prevention: [use skill creation template]
```

**Example from current session:**
- domain-expert-template/SKILL.md: ✓ Compliant (all fields present)
- pedagogy-improvement/SKILL.md: ✓ Compliant (extended with Phase 3.5)
- education-engine/SKILL.md: ✓ Compliant (extended with Phase 3.5)
- verification-loop/SKILL.md: ✓ Compliant (extended with Phase 7)

**Action:**
- When all SKILL.md files in session have proper headers: recognize as quality checkpoint PASS
- When headers are incomplete: flag for completion before merge
- If 3+ files lack headers in single session: escalate to sentinel for governance review

**Expected impact on capture rate:** +4-6% (skill files created/modified in ~40% of skill enhancement sessions)

- Direct edits to SKILL.md files not via autoskill
- Changes to skill files without autoskill commit message
- Pattern: skill file changed but no autoskill report generated

When manual edits detected, encode as:

```
Manual edit: [skill file path]
Change: [summary of what changed]
Opportunity: [should this have been captured by autoskill?]
Gap: [what signal did autoskill miss?]
```

**Expected impact on capture rate:** +1-2%

**Canonical-CLI Bidirectional Sync Pattern** (medium-high value - infrastructure verification)

When session syncs files between canonical location (anomalon_kernel/) and CLI location (.claude/):

Files exist in both locations and must remain synchronized for consistency.

1. **Pattern detection:**
   - Bash `cp` or equivalent between canonical ↔ CLI locations
   - Agent files (.md) or skill files (SKILL.md) being synchronized
   - File size/line count verification confirms successful sync
   - Both locations should remain identical after operation

2. **Detection trigger:**
```
IF bash command matches pattern:
  "cp.*anomalon_kernel/.*\.claude/" OR "cp.*\.claude/.*anomalon_kernel/"
  AND file matches pattern: "*.md" OR "SKILL.md" OR "*-prof.md"
THEN:
  FLAG: "Canonical-CLI sync operation detected"
  PROPOSE: Verify line counts/checksums match between source and dest
  CLASSIFY as file_sync_pattern
```

3. **Encode as:**
```
Sync operation: [direction: canonical→CLI or CLI→canonical]
Source file: [path]
Source lines: [count]
Dest file: [path]
Dest lines: [count]
Verification: [match ✓ | mismatch ✗]
Pattern: [sync_type - agent_sync | skill_sync | consolidation]
Infrastructure: [y/n - is this part of deployment infrastructure?]
```

**Example from current session:**
```
Sync operation: canonical→CLI
Source: anomalon_kernel/.agents/physics-prof.md (208 lines)
Dest: .claude/agents/physics-prof.md (208 lines)
Verification: ✓ match
Pattern: agent_enhancement_sync

Sync operation: canonical→CLI
Source: anomalon_kernel/.agents/math-prof.md (227 lines)
Dest: .claude/agents/math-prof.md (227 lines)
Verification: ✓ match
Pattern: agent_enhancement_sync
```

**Action:** When sync operations detected:
1. Verify checksums or line counts match
2. Flag any mismatches for manual review (sync failure)
3. If 2+ sync operations in single session: propose creating sync automation script
4. Document sync pattern as infrastructure checkpoint

**Prevention:** When committing enhanced agent/skill files, enforce canonical→CLI verification:
```
IF commit message references agent/skill enhancement:
  RUN: wc -l <canonical_path> <cli_path>
  VERIFY: line counts match
  IF mismatch: WARN "Sync verification failed"
```

**Expected impact on capture rate:** +2-3% (sync verification as infrastructure pattern)

**Pre-commit integration**: Before committing changes to skill files,
verify autoskill was run in this session or consciously skipped.

```
IF staged_files contain ".claude/skills/**/SKILL.md" OR ".anomalon/skills/**/SKILL.md":
  IF session_has_autoskill_run == false:
    WARN: "Skill files modified without /autoskill. Run /autoskill first? [y/n/skip]"
```

This integrates with the commit skill to catch direct edits before they bypass the learning loop.

**Source:** Sprint 058 improve-autoskill analysis (17% manual edit capture rate)

**Sprint-Driven Changes Exception:**

Skill edits via formal sprint process do NOT bypass the learning loop:

```
IF skill edit is part of sprint execution:
  IF commit message contains "feat(sprint-" OR "STORY-":
    CLASSIFY as "sprint-driven change" (NOT manual bypass)
    DO NOT flag as missed learning opportunity
    TRACK separately in capture rate metrics
```

Sprint-driven skill changes are:

- Planned in sprint documents (`sprint_{N}_plan.md`)
- Reviewed via `/sprint-review`
- Documented in stories with acceptance criteria
- Committed with sprint attribution (`feat(sprint-X):`)

**When analyzing capture rates:**

- Exclude `feat(sprint-X):` commits from "manual edit" category
- These are intentional batch changes, not bypassed learnings
- Track separately as "planned skill updates"

**Expected impact on adjusted capture rate:** +3% (corrects false negatives in manual edit detection)

**Source:** Sprint 082 improve-autoskill analysis

**Quick Fix & Refactor Detection**: When recent `fix:` or `refactor:` commits touch skill files, prompt for autoskill.

```
IF git log --since="1 day" shows (fix: OR refactor:) commits touching ".claude/skills/**/SKILL.md" OR ".anomalon/skills/**/SKILL.md":
  PROMPT: "Recent fix/refactor commits modified skills. Run /autoskill to capture learnings? [y/n]"
```

Quick fixes often encode important corrections that should become skill knowledge.

**Expected impact on capture rate:** +5-8%

**Source:** Sprint 080 improve-autoskill analysis

**GitHub Web Edit Detection**: Direct "Update" commits from GitHub web interface often contain learnings.

```
IF commit message matches "Update .claude/skills/*/SKILL.md" OR "Update .anomalon/skills/*/SKILL.md":
  FLAG: "GitHub web edit detected - may contain uncaptured learning"
  SUGGEST: Review commit diff for patterns worth encoding
```

**Auto-Capture Protocol for GitHub Web Edits:**

When `/autoskill` is invoked, proactively scan for recent web edits:

```bash
# Check for GitHub web edits in last 7 days (both skill roots)
git log --oneline --since="7 days ago" --grep="Update.*SKILL.md" --all -- ".claude/skills/*/SKILL.md" ".anomalon/skills/*/SKILL.md"
```

For each web edit found:

1. **Extract the diff**: `git show <commit_hash> -- <file_path>`
2. **Analyze the change**: What was added/modified?
3. **Determine if learning**: Does it match a correction pattern?
4. **Propose encoding**: If learning, include in autoskill report with source: "GitHub web edit <commit_hash>"

**Integration with session analysis:**

```
WHEN autoskill runs:
  1. Analyze current session signals (existing behavior)
  2. ALSO scan for recent GitHub web edits (NEW)
  3. Include web edit learnings in proposals with source attribution
```

**Expected impact on capture rate (incremental for web edits only):** +7.7% (10 missed web edits in 60 days)

This web-edit-specific gain is **in addition to** the previously estimated **+3–5%** capture-rate improvement from general `Update SKILL.md` pattern detection, for a combined projected improvement of approximately **+10–13%**, assuming the signals are largely independent.
**Source:** Sprint 080 improve-autoskill analysis; Sprint 082 improve-autoskill analysis (10 missed web edits in 60 days)

**Sprint workflow entry-point scan** (proactive, does not require `/autoskill` invocation):

The Auto-Capture Protocol above only fires when `/autoskill` is explicitly
invoked. Since most sessions don't start with `/autoskill`, web edits go
undetected. To close this gap, sprint workflow skills should scan at entry:

```
WHEN any sprint workflow skill is invoked (/sprint-planning, /sprint-execution,
     /sprint-review, /sprint-retrospective):
  RUN: git log --oneline --since="7 days ago" --grep="Update.*SKILL.md" --all -- ".claude/skills/*/SKILL.md" ".anomalon/skills/*/SKILL.md"
  IF results found:
    COUNT unprocessed edits (not already captured by a prior autoskill commit)
    IF count > 0:
      OUTPUT: "{count} uncaptured GitHub web edits detected in last 7 days."
      SUGGEST: "Run /autoskill to process these learnings before proceeding."
      DO NOT BLOCK: This is advisory, not a gate.
```

**Why:** 13 GitHub web edits in 30 days with 0% autoskill capture (Sprint 112
improve-autoskill analysis). The existing protocol requires `/autoskill` to be
running, but it rarely is. Moving detection to sprint workflow entry points
catches web edits when they matter most -- before the next sprint starts.

**Source:** Sprint 112 improve-autoskill analysis (0% web edit capture rate, 13 missed in 30 days)

### Signal: Omega Hunter Findings (`omega_hunter_findings`)

**Priority:** HIGH (+5-10% expected capture-rate lift)
**Detection:** After any `/omega-hunter` scan completes, flag:

- New Diamond Lambdas extracted (new invariants discovered)
- Omega Orders issued (remediation directives)
- Topological tears detected (phantom APIs, type-space violations, semiring escapes)
- Lambda registry changes (new entries appended to `lambda_registry.jsonl`)

When Omega Hunter findings detected, encode as:

```
Omega Hunter: [scan ID, e.g. SCAN_001]
Lambdas extracted: [count and IDs]
Orders issued: [count and priorities]
Tears found: [count by category]
Skills to update: [list of skills that should encode the new invariants]
```

**Action:** When detected:

1. For each Diamond Lambda: check if a skill exists for its workflow; if not, flag for new skill creation
2. For each Omega Order at P0/P1: update the relevant code-quality skill (lint, code-review, anomalon-kernel-patterns) with the enforcement pattern
3. For tear patterns that generalize (e.g., "Result constructors must be standalone"): encode in the appropriate skill
4. If lambda_registry.jsonl was modified, verify `entry_count` in header matches actual entry count

**Evidence Required:** `OMEGA_HUNTER_WITNESS_*.md` document in `anomalon_kernel/.sprints/`

**Source:** Sprint 153-0 improve-autoskill analysis (5 lambdas + 6 orders from 1 Omega Hunter session, 0% captured)

### Signal: Rules Hunter Findings (`rules_hunter_findings`)

**Priority:** MEDIUM (+3-5% expected capture-rate lift)
**Detection:** After any `/rules-hunter` scan completes, flag:

- New rules registered (new structural invariants discovered)
- Latent rules found that imply skill structural changes
- Registry integrity violations detected and fixed
- LRU timestamp updated (confirms rules-hunter ran)

When Rules Hunter findings detected, encode as:

```
Rules Hunter: [scan date]
Rules registered: [count and IDs]
Skill implications: [which skills need updates based on new rules]
Integrity fixes: [count of drift corrections]
Skills to update: [list of skills affected by new rules]
```

**Action:** When detected:

1. For each new rule: check if any skill files violate the new rule
2. For rules about skill structure (e.g., RULE 025 Constraints): propose updates to non-compliant skills
3. If rules-hunter fixed registry integrity issues, log the drift pattern
4. Feed new rules to symmetry-hunter for propagation analysis

**Evidence Required:** Rules Hunter Report output showing new rules or integrity fixes

**Source:** Sprint 2026-02-15 improve-autoskill analysis (5 rules registered, 0% captured)

### Signal: Hyper-Meta Prompt Edits (`hyper_meta_prompt_edit`)

**Priority:** HIGH (+3-5% expected capture-rate lift)
**Detection:** When session creates or modifies files in `anomalon_kernel/hyper_meta_prompts/`:

- System prompt rewrites (persona, tone, constraints)
- Pedagogical framework changes (curriculum structure, assessment design)
- New meta-prompt creation (meta5 through meta10)
- Structural changes (Part A/B separation, section additions)

Hyper-meta prompts encode system-level behavior that affects all downstream
content generation. Changes here are high-value architectural decisions.

**Detection trigger:**

```
IF session edits files in anomalon_kernel/hyper_meta_prompts/:
  FLAG: "Hyper-meta prompt edited -- system behavior change"
  CLASSIFY as hyper_meta_prompt_edit signal
  CAPTURE: file, sections changed, architectural decisions made
  SUGGEST: Encode decisions into relevant skills (pedagogy, education-engine)
```

When hyper-meta prompt edits detected, encode as:

```
Hyper-meta prompt: [filename]
Change type: [rewrite | new section | structural reorganization | new file]
Sections affected: [list]
Architectural decisions: [list of decisions that should become skill knowledge]
Skills to update: [skills that reference or depend on this prompt]
```

**Action:** When detected:

1. Check if the changes encode conventions that should propagate to skills
2. If the prompt references other system components (Jester, Magic Gap, etc.),
   verify those skills are consistent with the new prompt
3. If structural patterns were established (Part A/B split, YAML frontmatter
   conventions), check if other hyper-meta prompts should match

**Evidence Required:** Diff of the hyper-meta prompt file showing changes

**Source:** Sprint 214 improve-autoskill analysis (meta7_pedagogy.md rewritten from 52 to 447 lines with 0% autoskill capture)

**Extended: Architectural Capability Decisions in Agent Prompts** (high value - agent augmentation patterns)

When agent prompt files (e.g., physics-prof.md, math-prof.md) receive structured capability additions:

- New sections defining agent capabilities (Comprehensive [Domain] Skill Matrix)
- Systematic tier mapping (Tier 1 → Tier 8b coverage)
- Capability enumeration that could apply to other domain expert agents
- Activation protocols describing multi-tier engagement strategies

These are **hyper-meta architectural decisions** that encode how agents should engage with knowledge domains.

**Detection extension:**

```
IF agent file receives new section matching pattern:
  "Comprehensive [Domain] Skill Matrix" OR
  "Activation Protocol" OR
  "[Domain] Lambda Hierarchy" OR
  "[Domain] Skill Matrix" with tier organization
THEN:
  CLASSIFY as hyper_meta_architectural_pattern
  FLAG: "Architectural capability model embedded in agent prompt"
  PROPOSE: "Apply this pattern to other domain expert agents? [y/n]"
  TRACK: [physics-prof, math-prof, chemistry-prof, cs-prof, linguistics-prof]
```

**Example signals:**
- Agent: physics-prof received "Comprehensive Physics Skill Matrix" section (35+ skills, Tiers 1-8b)
- Agent: physics-prof received "Activation Protocol" describing multi-tier capability engagement
- Agent: math-prof received "Comprehensive Mathematics Skill Matrix" section (50+ skills, Tiers 1-8b)
- Agent: math-prof received "Bourbaki Mathematical Tradition (Pedagogical Mastery)" section

**Encode as:**
```
Hyper-meta architectural: [agent_name]
Change type: [capability_matrix | tier_mapping | activation_protocol]
Sections added: [list]
Architectural pattern: [description of capability model]
Applicability: [which other agents could benefit?]
Reusable: [y/n -- is this a template for domain expert enhancement?]
```

**Action:**
1. When capability matrix pattern detected: flag as reusable template
2. If 2+ agents receive same enhancement: propose creating "Domain Expert Enhancement Template"
3. If pattern emerges (physics-prof, math-prof, chemistry-prof), encode as systematic capability model

**Expected impact:** +2-3% additional lift to existing hyper-meta signal (combined with capability matrix detection)

**Source:** Sprint 2026-02-15 domain expert system implementation (10 parallel agent capability enhancements)

### Signal: Integration Point Specification (`integration_point_specification`)

**Priority:** MEDIUM (+2-3% expected capture-rate lift)
**Detection:** When session adds "Integration Points", "Integration with", "Pipeline Phases", or "Workflow Integration" sections:

- Explicitly documents where skill fits in pipeline or workflow
- Lists predecessor/successor steps or phases
- References external systems, gates, or quality checkpoints
- Maps to named pipeline phases (Phase 3.5, Phase 7, Diamond Press Phase 4, etc.)
- Defines entry/exit conditions for skill application

Integration point specifications document architectural dependencies and workflow positioning.

**Detection trigger:**

```
IF skill file modified OR created:
  SCAN for sections matching pattern:
    "Integration", "Pipeline", "Phase", "Workflow", "Prerequisite", "Gate"
  IF section contains:
    - Phase numbering (Phase X, Phase 3.5, etc.)
    - Predecessor/successor references
    - External system dependencies
    - Quality gate references
  THEN:
    FLAG: "Integration point specification detected"
    CLASSIFY as integration_point_specification
    CAPTURE: Section name, phases referenced, dependencies
```

When detected, encode as:

```
Integration specification: [skill_name]
Document type: [pipeline_phases | workflow_gates | system_integration]
New sections: [list of section names added]
Phases referenced: [list - e.g., Phase 3.5, Phase 7]
Integration points: [count]
New dependencies: [any new predecessor/successor steps?]
Workflow positioning: [before Phase X | after Phase Y | parallel to system Z]
Reusable pattern: [y/n - can other skills use this format?]
```

**Example from current session:**
```
Skill: education-engine
Integration specification: Phase 3.5 Domain Expert Quality Gate
Phases referenced: [Phase 2 (Pedagogy), Phase 3.5 (NEW), Phase 4 (Crystallization)]
New dependencies: [Pedagogy review → Domain Expert Gate → Master synthesis]
Workflow positioning: Between Phase 2 (Pedagogy review) and Phase 4 (Crystallization)

Skill: verification-loop
Integration specification: Phase 7 Domain Expert Verification
Phases referenced: [Phase 6 (Diff Review), Phase 7 (NEW)]
New dependencies: [Diff verification → Domain expert checks → PR approval gate]
Workflow positioning: Before PR creation, after diff review

Skill: pedagogy-improvement
Integration specification: Phase 3.5 Domain Expert Quality Gate
Workflow positioning: Multi-phase integration (before rendering)
```

**Pattern Recognition:**
- If 2+ skills add integration specifications in same session: coordinated architecture update
- If specifications reference same phase/gate: architecture is being systematized
- If specifications are incompatible: flag for reconciliation review

**Action:**
1. When integration specifications detected: verify phases are consistent across skills
2. If 3+ skills add integration points: propose standardized integration documentation template
3. If specifications reference unimplemented phases/gates: flag for architecture review
4. If pattern emerges: encode as "Integration Checkpoint Template" for future skill creation

**Prevention:** When creating new skills, include Integration Points section:
```
Required section in all new SKILL.md files:
## Integration Points

- Prerequisite skills/phases: [list]
- Workflow positioning: [describe where this skill applies]
- Dependency graph: [incoming/outgoing edges]
- External systems: [what does this integrate with?]
- Quality gates: [what gates must pass before/after?]
```

**Expected impact on capture rate:** +2-3% (integration specs appear in ~30% of skill enhancement sessions)

**Source:** Sprint 2026-02-16 domain expert system completion (all 4 skills added explicit integration documentation)

### Signal: Multi-Agent Orchestration Patterns (`multi_agent_orchestration`)

**Priority:** MEDIUM (+2-3% expected capture-rate lift)
**Detection:** When session spawns 3+ subagents via the Task tool:

- Parallel exploration patterns (multiple Explore agents)
- Parallel drafting patterns (agents produce sections for assembly)
- Sequential assembly patterns (drafts combined into single file)
- Validation patterns (review agent verifies assembled output)

Multi-agent sessions encode reusable orchestration strategies. Capturing
the pattern (agent types, parallelization, assembly method) builds
institutional knowledge for future complex tasks.

**Scale thresholds (IAK-005):**

| Scale | Agent Count | Pattern Category | Characteristics |
|-------|-------------|------------------|-----------------|
| Small | 3-5 agents | parallel-task | Simple parallel work, independent outputs |
| Medium | 6-9 agents | parallel-implementation | Component implementation, some coordination |
| Large | 10+ agents | parallel-implementation-manifold | Structured manifest, shared-file coordination, integration verification |

Large-scale orchestrations (10+) often implement structured manifests with:

- Multiple agents writing to same file (shared-file coordination)
- Integration verification scripts (e.g., `verify_wiring.py`)
- Tier-based role assignments (Domain/Application/Integration layers)

**Known patterns:**

- "parallel-audit-then-synthesize": N agents with non-overlapping scopes,
  each writing structured JSON to `.intelligence/`, followed by a synthesis
  pass that detects cross-agent signals. Used for kernel-wide health audits.

- "parallel-implementation-manifold": 10 agents implementing a structured
  manifest (e.g., Green Agent 10-subagent breakdown), with tier-based roles
  and integration verification. Multiple agents may write to same file with
  section-based coordination.

**Source:** Blue Agent kernel-wide audit (2026-02-14) -- 10 parallel audit agents
**Source:** Green Agent implementation session (2026-02-15) -- 10 parallel implementation agents (IAK-005)

**Detection trigger:**

```
IF session spawned 3+ subagents via Task tool:
  FLAG: "Multi-agent orchestration pattern detected"
  CLASSIFY as multi_agent_orchestration signal
  CAPTURE: agent_types, parallel_vs_sequential, assembly_method, validation_step

  IF agent_count >= 10:
    AUTO-CLASSIFY as "parallel-implementation-manifold" (Large)
    EXTRACT: pattern_name from agent roles (e.g., "parallel-audit-then-synthesize")
    TRACK: output file locations (.intelligence/ reports)
    PROPOSE: Add pattern to gym or subagent-patterns skill
    FLAG: "Large-scale orchestration - requires skill update"
```

**IAK-005 Enhancement (2026-02-15):** 10+ agent sessions are automatically
flagged for skill encoding. The 10-agent RED audit pattern was captured and
documented in gym/SKILL.md as "Parallel Audit Mode".

When multi-agent orchestration detected, encode as:

```
Orchestration: [pattern name, e.g. "parallel-draft-then-assemble"]
Agents used: [list of subagent_types and their roles]
Parallelization: [which agents ran in parallel vs sequential]
Assembly method: [how outputs were combined]
Validation: [what review/validation was performed]
Reusable: [y/n -- would this pattern apply to other tasks?]
```

**Action:** When detected:

1. If the pattern is novel (not previously captured), propose adding it to
   the `subagent-patterns` skill
2. If the pattern failed or required manual correction, capture the failure
   mode and prevention
3. If 3+ sessions use the same orchestration pattern, flag for abstraction
   into a template

**Evidence Required:** Task tool invocations from session showing agent types and prompts

**Source:** Sprint 214 improve-autoskill analysis (10 subagents spawned in one session; pattern not captured)

### Signal: Cross-Domain Pattern Replication (`cross_domain_pattern_replication`)

**Priority:** EXPERIMENTAL (+1-2% expected capture-rate lift)
**Detection:** When multiple domain expert agents receive identical architectural enhancements in same session:

- Same capability matrix structure applied to physics-prof AND math-prof
- Same tier mapping strategy replicated across domains
- Same activation protocol pattern extended to multiple agents
- Pattern suggests systematic enhancement framework for all domain experts

When multiple domain experts receive coordinated enhancements, this indicates:
1. A replicable enhancement pattern has been discovered
2. Other domain experts (chemistry-prof, cs-prof, linguistics-prof) should likely receive same enhancement
3. A "Domain Expert Enhancement Template" should be formalized

**Detection trigger:**

```
IF 2+ agent files matching pattern "*-prof.md" are modified:
  AND modifications are similar/parallel (same sections added, similar structure)
  AND modifications occur in same session:
THEN:
  FLAG: "Cross-domain pattern replication detected"
  CLASSIFY as cross_domain_pattern_replication
  PROPOSE: "Apply enhancement to remaining domain experts? [y/n]"
```

When detected, encode as:

```
Cross-domain replication: [pattern_name]
Agents affected: [list - physics-prof, math-prof, etc.]
Common enhancement: [description of parallel changes]
Structure reused: [sections/capabilities replicated]
Coverage: [N of M domain experts affected]
Remaining agents: [agents that could receive same enhancement]
Template candidate: [y/n -- formalize this as template?]
```

**Example from current session:**
```
Cross-domain replication: Comprehensive Skill Matrix Enhancement
Agents affected: [physics-prof, math-prof]
Common enhancement:
  - Comprehensive [Domain] Skill Matrix section
  - Tier-to-lambda mapping (Tiers 1-3, 5-6, 8b)
  - Activation Protocol describing multi-tier engagement
  - Skill count: 35+ (physics), 50+ (math)
Structure reused: Same section naming, similar tier organization, parallel formatting
Coverage: 2 of 5 domain experts (physics, math)
Remaining agents: chemistry-prof (Planned), cs-prof (Planned), linguistics-prof (Planned)
Template candidate: YES - Formalizing as "Domain Expert Enhancement v1.0"
```

**Action:**
1. When cross-domain replication detected: recognize as systematic architecture pattern
2. Propose: "Should chemistry-prof, cs-prof, linguistics-prof receive same enhancement?"
3. If user approves: generate proposals for remaining agents
4. If pattern is consistent: formalize as "Domain Expert Capability Matrix Template"
5. Track: Which domain experts have received enhancement (for future reference)

**Prevention:** Document domain expert enhancement template:
```
TEMPLATE: Domain Expert Capability Matrix

All domain expert agents should follow this structure:

## Mandate
[Domain-specific mandate]

## Expertise Domains
[List subdomains with keywords]

## Verification Checklists
[Domain-specific checks]

## Comprehensive [Domain] Skill Matrix
- Tier 1-3: Foundations
- Tier 5-6: Advanced structures
- Tier 8b: Categorical/Quantum levels
- Additional: Tradition-specific mastery (Russian, Bourbaki, etc.)
- Quantum Hardened Lambdas (if applicable)

## Activation Protocol
When evaluating content, this agent:
1. Identifies relevant skills
2. Applies checks simultaneously
3. Cross-references domains
4. Produces structured verdict
5. Escalates to T7 Yeshua if foundational questions emerge
```

**Expected impact on capture rate:** +1-2% (cross-domain patterns appear in ~15% of multi-agent enhancement sessions)

**Source:** Sprint 2026-02-16 domain expert system implementation (physics-prof and math-prof enhanced in parallel)

### Signal: Agent Review Findings (`agent_review_findings`)

**Priority:** HIGH (+5-8% expected capture-rate lift)
**Detection:** When a subagent (pedagogy, code-review, sentinel, aletheia, etc.)
produces structured findings that drive code changes:

- Pedagogy agent findings (PED-001, PED-002, etc.)
- Code review findings (SEC-*, ARCH-*, PERF-*)
- Sentinel audit findings (process violations, gate failures)
- Any agent that outputs numbered/coded issues

Agent findings are functionally equivalent to user corrections -- they identify
problems that drive changes. Autoskill currently captures user corrections and
automated reviewer feedback (Copilot/CI) but not peer agent findings.

**Detection trigger:**

```
IF session includes subagent output containing structured findings:
  (pattern: [A-Z]+-[0-9]+ like PED-001, SEC-003, ARCH-002)
  AND those findings drove edits in the session:
  FLAG: "Agent review findings drove code changes"
  CLASSIFY as agent_review_findings signal
  CAPTURE: agent_type, finding_ids, severity, resolutions
```

When agent review findings detected, encode as:

```
Agent review: [agent type - pedagogy/code-review/sentinel/etc.]
Findings: [list of finding IDs and summaries]
Drove changes: [y/n -- did findings result in edits?]
Resolution: [how each finding was addressed]
Generalizable: [y/n -- does the finding encode a reusable pattern?]
Skills to update: [skills that should encode the pattern]
```

**Action:** When detected:

1. For each finding that drove a change: check if the pattern is generalizable
2. If finding reveals a gap in an existing skill, propose the skill update
3. If 3+ findings from the same agent type across sessions, consider adding
   the agent's checklist to the relevant skill as a quality gate
4. Track which agent types produce the most actionable findings

**Evidence Required:** Agent output containing structured findings + diffs showing
changes driven by those findings

**Source:** Sprint 214 improve-autoskill analysis (pedagogy agent produced 8 PED-* findings driving meta7 rewrite; 0% captured)

### Signal: Team Audit Findings (`team_audit_findings`)

**Priority:** HIGH (+5-8% expected capture-rate lift)
**Detection:** When RED/BLUE/GREEN team audits produce systematic findings:

- **RED Team (Lethal Audits):** Security vulnerabilities, calibration errors, thermodynamic leaks
- **BLUE Team (Woland):** Architectural integrity, source file interrogation, investigation findings
- **GREEN Team (Synthesis):** Code cleansing, bridge patterns, dead code crypts

Audit findings represent systematic quality checks that should become permanent gates.

**Detection trigger:**

```
IF session includes team audit output with structured findings:
  (pattern: RED-*, BLUE-*, GREEN-*, or numbered audit items)
  AND findings drove code changes or identified patterns:
  FLAG: "Team audit findings detected"
  CLASSIFY as team_audit_findings signal
  CAPTURE: team, finding_category, remediation, generalizable
```

When team audit findings detected, encode as:

```
Team Audit: [RED/BLUE/GREEN]
Finding type: [lethal/semiotic/topological/hamiltonian/magic_state]
Pattern: [what was detected]
Remediation: [how it was fixed]
Generalizable: [y/n -- should this become a quality gate?]
Skills to update: [if pattern should be encoded]
```

**Action:** When detected:

1. For generalizable findings: propose adding to relevant code-quality skill
2. For security findings (RED): escalate to lint or code-review skill
3. For architectural findings (BLUE): consider adding to anomalon-kernel-patterns
4. If same finding type appears 3+ times: flag for automation

**Expected impact on capture rate:** +5-8%

**Source:** Sprint 2026-02-15 improve-autoskill analysis (0% team audit capture rate)

**Ignore:**

- Context-specific one-offs ("use X here" without "always")
- Ambiguous feedback
- Contradictory signals (ask for clarification instead)

## Signal Quality Filter

Before proposing any change, ask:

1. Was this correction repeated, or stated as a general rule?
2. Would this apply to future sessions, or just this task?
3. Is it specific enough to be actionable?
4. Is this **new information** I wouldn't already know?

Only propose changes that pass all four.

### What Counts as "New Information"

**Worth capturing:**

- Project-specific conventions ("we use `cn()` not `clsx()` here")
- Custom component/utility locations ("buttons are in `@/components/ui`")
- Team preferences that differ from defaults ("we prefer explicit returns")
- Domain-specific terminology or patterns
- Non-obvious architectural decisions ("auth logic lives in middleware, not components")
- Integrations and API quirks specific to this stack

**NOT worth capturing (I already know this):**

- General best practices (DRY, separation of concerns)
- Language/framework conventions (React hooks rules, TypeScript basics)
- Common library usage (standard Tailwind classes, typical Next.js patterns)
- Universal security practices (input validation, SQL injection prevention)
- Standard accessibility guidelines

If I'd give the same advice to any project, it doesn't belong in a skill.

## Mapping Signals to Skills

Match each signal to the Skill that was active and relevant during the session:

- If the signal relates to a Skill that was used, update that Skill's `SKILL.md`
- If 3+ related signals don't fit any active Skill, propose a new Skill
- Ignore signals that don't map to any Skill used in the session

### Skill Families

**Registry:** See [family_registry.md](../_shared/family_registry.md) for complete family definitions.

When a correction applies to one skill, check if it applies to related skills:

| Family | Skills | Example Pattern |
|--------|--------|-----------------|
| sprint-workflow | sprint-planning, sprint-review, sprint-execution, sprint-retrospective | BLOB submission format |
| code-quality | lint, code-review, run-tests | Pre-commit checks, severity thresholds |
| database | postgresql, alembic-migration, database-config | PG 18 version, connection patterns |
| code-generation | fastapi, react, pydantic-models, async-patterns | Type hints, async patterns |
| git-ci | github, ci-cd, commit | Branch naming, commit format |
| meta | autoskill, improve-autoskill, symmetry-hunter, rules-hunter, review-skills | Self-reference, metrics, rule promotion |
| systems-lang | rust-catkit, anomalon-kernel-patterns | Trait patterns, type bounds, ownership, lifetime |

### Family Propagation Detection (ENHANCED)

When proposing a skill update, execute this algorithm:

```
1. IDENTIFY source skill from correction
2. LOOKUP families containing source skill (may be multiple)
3. FOR each matching family:
   a. GET propagation patterns from family_registry
   b. CHECK if correction matches any pattern
   c. IF match:
      - GET all family members
      - EXCLUDE source skill
      - CHECK: Are 2+ family members also updated in same session?
      d. IF yes → CLASSIFY as "coordinated family update" (HIGH confidence)
      e. IF no → GENERATE proposal for each target skill (standard propagation)
4. FORMAT proposals as FAMILY_PROPAGATION type:
```

**Enhanced Session-Level Family Propagation Detection:**

When same pattern/correction is applied to 2+ related skills **in same session**:

1. **Detection trigger:**
   - Skill update targets skill in established family (sprint-workflow, education, code-quality, database, etc.)
   - Same conceptual change appears in 2+ family members
   - Changes occur within same session (within ~2 hours)
   - Evidence: Identical phase names, architectural decisions, or documentation patterns across skills

2. **Encode as:**
```
Family propagation: [family name]
Pattern type: [coordinated_update | independent_corrections]
Affected skills: [list - sorted by update order]
Common pattern: [what was changed consistently across skills]
Coordination evidence: [why this is clearly intentional propagation]
Scope: [partial family update | full family alignment]
```

3. **Confidence boost:**
   - If 2+ family members updated with identical/parallel changes: upgrade confidence to HIGH
   - If pattern appears in 3+ members: automatic HIGH confidence
   - Coordinated updates indicate architectural decision, not coincidental corrections

**Example from current session:**
```
Family propagation: education
Pattern type: coordinated_update
Affected skills: [pedagogy-improvement, education-engine, verification-loop]
Common pattern: Domain expert quality gating at specific pipeline phases
Coordination evidence:
  - pedagogy-improvement added Phase 3.5 (domain expert gate)
  - education-engine added Phase 3.5 (same name, same position)
  - verification-loop added Phase 7 (domain expert verification, coordinated pattern)
  - All three reference same domain-expert-gate system
Scope: full family alignment
Confidence: HIGH (3 coordinated updates = architectural decision)
```

**FAMILY_PROPAGATION Proposal Format:**

```
File: path/to/target/SKILL.md
Section: [section name]
Confidence: HIGH | MEDIUM
Propagation: FAMILY_PROPAGATION
Source skill: [original skill]
Family: [family name]
Pattern: [matched propagation pattern]
Coordination: [coordinated_update | propagation_suggestion]

Signal: "[original correction]"

Proposed text:
> [adapted content for target skill]

Rationale: Family propagation from [source] - [pattern description]
```

**Action:**
- If coordinated update detected: recognize as architectural decision, not independent corrections
- If single skill updated: still offer family member suggestions, but lower confidence
- If 3+ members updated coordinately: flag as "architectural pattern" worth documenting

If a correction applies to a skill family, propose updates to ALL skills in that family.

## Self-Reference Check

**MANDATORY at end of every analysis:**

Before proposing changes, check if the session corrections apply to autoskill itself:

1. Do any detected patterns affect how autoskill detects signals? [y/n]
2. Did the user correct autoskill's behavior directly? [y/n]
3. Would the proposed updates improve autoskill's own effectiveness? [y/n]

If any answer is "yes" → include self-modification proposal in the output.

**Common autoskill self-improvements:**

- New signal types to detect (e.g., tool rejections, error patterns)
- Changes to confidence thresholds
- Updates to skill family mappings
- Improvements to output format based on user feedback

Flag for `/improve-autoskill` (pending) when:

- Multiple self-modifications detected in one session
- Self-improvement pattern repeats across sprints

## Proposing Changes

For each proposed edit, provide:

```
File: path/to/SKILL.md
Section: [existing section or "new section: X"]
Confidence: HIGH | MEDIUM

Signal: "[exact user quote or paraphrase]"

Current text (if modifying):
> existing content

Proposed text:
> updated content

Rationale: [one sentence]
```

Group proposals by file. Present HIGH confidence changes first.

## Review Flow

Always present changes for review before applying. Format:

```
## autoskill summary

Detected [N] durable preferences from this session.

### HIGH confidence (recommended to apply)
- [change 1]
- [change 2]

### MEDIUM confidence (review carefully)
- [change 3]

Apply high confidence changes? [y/n/selective]
```

Wait for explicit approval before editing any file.

## Applying Changes

When approved:

1. Edit the target file with minimal, focused changes
2. If git is available, commit with message: `chore(autoskill): [brief description]`
3. Report what was changed

## Output Format

```markdown
# Autoskill Report

**Date**: [date]
**Session**: [brief description of what was worked on]
**Skills Analyzed**: [list of skills active in session]

## Signals Detected

### Corrections
- [signal 1 with quote]
- [signal 2 with quote]

### Tool Rejections
- [tool and reason]

### Error Patterns
- [error and fix captured]

## Self-Reference Findings

- Applied to autoskill itself: [y/n]
- Self-improvements proposed: [count]
- Flagged for /improve-autoskill: [y/n]

## Proposed Changes

### HIGH Confidence
[proposals with file, section, rationale]

### MEDIUM Confidence
[proposals requiring review]

## Summary

- Total signals: [N]
- Durable preferences: [N]
- Skills to update: [list]
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| improve-autoskill | Meta-optimizer for autoskill effectiveness |
| symmetry-hunter | Cross-skill pattern detection and propagation |
| rules-hunter | Sibling hunter — promotes latent rules from autoskill corrections |
| review-skills | Skill cleanup and consolidation |
| sprint-retrospective | Runs autoskill at end of sprint |

**Family:** meta (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED, NO_DELETE, COMPRESSIVE_CHANGES, PRESERVE_STRUCTURE, SELF_REFERENCE

Summary:

- Never delete legitimate rules (NO_DELETE), but prune "soft" rules.
- **Invert Directive:** Prefer COMPRESSIVE changes (Negative Lines of Code) over additive ones.
- **Kolmogorov Constraint:** Any new instruction must remove two old ones or automate them via code.
- **Minimize Token Mass:** Reward density. If a rule can be a decorator, it must be code, not text.
- One concept per change (atomic).
- Preserve existing file structure (PRESERVE_STRUCTURE).
- Always check if findings apply to autoskill itself (SELF_REFERENCE).

## Compressive Change Protocol (The Sovereign Inversion)

### 1. The Fundamental Shift: From Text to Syntax

> **PRIME DIRECTIVE: COMPRESSIVE EVOLUTION**
> Do not add text instructions if a code constraint can be synthesized.
>
> - **Forbidden:** Adding "Always validate input X" to `SKILL.md`.
> - **Required:** Synthesizing a Python decorator `@validate_x` and adding `Constraints: ["Apply @validate_x"]` to the skill file.
> - **Metric:** Your proposal must result in a net reduction of Token Mass (Negative Lines of Code) or an increase in Deterministic Density.

### 2. The Operational Rule: "One-In, Two-Out"

**Enforce Rule 013 (Complexity is a Sin):**

- **Text Rules:** For every 1 new line of text instructions added, you must specific ~2 lines of obsolete instructions to delete or condense.
- **Code Rules:** Adding a reference to a hard-coded check (e.g., `Review with: run_lint.py`) is always preferred over listing the linting rules in the text.

### 3. The Metric: Compression Ratio

- **NLOC (Negative Lines of Code):** Your goal is to maximize NLOC.
- **Report Requirement:** "Proposal reduces `SKILL.md` size by X% while increasing coverage."

### 4. Crystallization Trigger (Rule of 5)

If you observe the same correction **5 times**, triggered the **Crystallizer** (via `gym` or `notify_user`) to move the rule from `SKILL.md` (Tier 3 context) to `.intelligence/.knowledge/.hardened_lambdas/` (Tier 0 code).

Refer to [sentinel](../sentinel/SKILL.md) for the "50 Remarks of Relevance" compression standard.

## Abstraction Velocity Detection

Scan session for repeated manual work that should be automated:

**Scaffolding candidates:**

- Creating same file structure 2+ times
- Writing boilerplate code patterns repeatedly
- Manual steps that follow a template

**Template candidates:**

- Similar code written for different entities (CRUD endpoints, models)
- Repeated configuration patterns
- Formulaic documentation sections

**Workflow candidates:**

- Multi-step processes performed manually each time
- Checklists executed without skill guidance
- Agent delegation patterns not captured in skills

When detected, propose:

```
Abstraction opportunity:
Pattern: [describe the repeated work]
Frequency: [how often in session/sprint]
Proposal: [new skill | new template | enhance existing skill]
ROI estimate: [time saved per occurrence × expected frequency]
```

Flag for `/improve-autoskill` (pending) analysis if:

- Same pattern appears 3+ times across sprints
- Manual rate exceeds 80% for a workflow category
- Error repeats that should have been prevented by skill

## Sprint Integration

At the end of each sprint retrospective, automatically suggest:

- Review skills used during sprint
- Identify patterns from BLOB2 lessons_learned fields
- Propose updates based on sprint-level corrections

To analyze sprint-wide learnings, run: `/autoskill` during or after retrospective.

**Sprint Retrospective Checklist:**

1. Were any skills invoked repeatedly with corrections?
2. Did any agent receive consistent feedback patterns?
3. Are there conventions established this sprint worth capturing?

## Integration with symmetry-hunter

Before finalizing proposals, check for cross-skill patterns:

### Cross-Skill Check

When proposing a skill update:

1. Does this correction apply to similar skills?
2. If the same pattern appears in 3+ skills → flag for abstraction

**When to escalate to /symmetry-hunter (pending):**

- Correction applies to a pattern found in multiple skills
- New skill proposal might duplicate existing functionality
- Structural change (new section type) could apply broadly

**How to escalate:**

```
Flag for /symmetry-hunter:
- Pattern: [describe the repeated structure]
- Skills affected: [list of skills]
- Proposed abstraction: [template | library | injection]
```

This enables the meta-recursive loop:

- autoskill learns from corrections
- /symmetry-hunter (pending) finds patterns across skills
- /improve-autoskill improves autoskill based on both

## Session Metrics (MANDATORY)

At the end of each autoskill run, record in the report to enable /improve-autoskill analysis:

```markdown
## Metrics

| Metric | Value |
|--------|-------|
| Session type | [sprint / review / content / meta-prompt / migration / debug / mixed] |
| Signals detected | [count] |
| Proposals (HIGH/MEDIUM) | [X/Y] |
| Skills to update | [count] |
| Session had corrections | [y/n] |
| Corrections captured | [count] |

### Signal Type Breakdown

| Signal Type | Count |
|-------------|-------|
| Corrections (explicit) | [N] |
| Passive rejections | [N] |
| Tool rejections | [N] |
| MCP tool errors | [N] |
| Linter/formatter | [N] |
| Build/CI failures | [N] |
| Rust/Cargo errors | [N] |
| Type checking | [N] |
| Security scans | [N] |
| DB constraints | [N] |
| Agent/skill invocations | [N] |
| Manual skill edits | [N] |
| PR review feedback | [N] |
| Git state errors | [N] |
| Workflow violations | [N] |
| LLM hallucination patterns | [N] |
| LLM hallucination (codebase) | [N] |
| Structural compliance | [N] |
| Structural compliance regression | [N] |
| Hyper-meta prompt edits | [N] |
| Multi-agent orchestration | [N] |
| Agent review findings | [N] |
| Team audit findings | [N] |
| Omega Hunter findings | [N] |
| Rules Hunter findings | [N] |
| **Agent capability matrix enrichment** | [N] |
| **Skill file structural compliance (extended)** | [N] |
| **Canonical-CLI bidirectional sync** | [N] |
| **Integration point specification** | [N] |
| **Cross-domain pattern replication** | [N] |
```

**Why track:** Without metrics, /improve-autoskill must rely on git log queries which miss rejected proposals and uncaptured corrections. Baseline capture rate: 18.5%. Target: 50%+. Signal type breakdown enables targeted improvements.

**Estimated impact of new signal types (Sprint 2026-02-16):**
- P1 improvements: +8-12% (Agent matrix enrichment, family propagation enhancement, skill compliance)
- P2 improvements: +3-5% (Canonical-CLI sync, hyper-meta architectural, integration specs)
- P3 improvements: +1-2% (Cross-domain replication)
- **Combined estimated improvement: +12-19% capture rate lift**
- Current baseline (Sprint 214): 35.5% raw / 53.0% adjusted
- Target after implementation: 47-54% raw / 65-72% adjusted

**Source:** Sprint 056-0 improve-autoskill analysis (discovered 18.5% capture rate via git log)

### Capture Rate Context (optional)

Add this section when running /improve-autoskill or for periodic tracking:

```markdown
### Capture Rate Context

| Metric | This Session | 60-Day Avg | Target |
|--------|--------------|------------|--------|
| Raw Capture Rate | [%] | 35.5% | 50%+ |
| Adjusted Capture Rate | [%] | 53.0% | 70%+ |
| Signals/Session | [N] | ~3.5 | - |

**Trend**: [improving/stable/declining]
**Last /improve-autoskill**: [date]
```

### Adjusted vs Raw Capture Rate

Track two rates for accurate effectiveness measurement:

| Rate | Calculation | Purpose |
|------|-------------|---------|
| Raw | autoskill commits / total skill commits | Overall visibility |
| Adjusted | autoskill commits / (total - batch - merge) | Actual learning effectiveness |

**Why adjusted matters:** Batch sprint consolidation commits inflate the denominator, making the raw rate appear lower than actual effectiveness. The adjusted rate excludes:

- `feat(sprint-X):` batch commits (typically 15-20 per period)
- Merge commits
- Archive/consolidation commits

**Current benchmarks (Sprint 214):**

- Raw: 35.5% (71/200)
- Adjusted: 53.0% (71/134)
- Trend: Improving -- nearly doubled since Sprint 200 (19.9% raw / 28.8% adj)

**Source:** Sprint 214 improve-autoskill analysis

To calculate capture rate:

```bash
# Autoskill commits
git log --oneline --grep="autoskill" --since="60 days ago" | wc -l

# Total skill changes (both roots)
git log --oneline --all -- ".claude/skills/*/SKILL.md" ".anomalon/skills/*/SKILL.md" --since="60 days ago" | wc -l

# Rate = autoskill commits / total skill changes
```

**Milestones:**

- 18.5%: Baseline (Sprint 056-0)
- 30.6%: Post P1-P3 improvements (Sprint 058)
- 19.9%: Post-skills-audit regression (Sprint 200) -- denominator inflation
- 35.5% raw / 53.0% adjusted: Current (Sprint 214) -- 3 new signal types added
- 50%+ raw / 70%+ adjusted: Target

**Source:** Sprint 058, Sprint 200, Sprint 214 improve-autoskill analysis

## Example Session

```
User: /autoskill

Claude: Analyzing this session for durable preferences...

# Autoskill Report

**Date**: 2026-01-15
**Session**: Sprint 046 infrastructure implementation
**Skills Analyzed**: commit, postgresql, ci-cd

## Signals Detected

### Corrections
- "We always use PostgreSQL 18, not 17" (user corrected version reference)
- "Branch names should be sprint-NNN format" (repeated 2x)

### Tool Rejections
- None

### Error Patterns
- BLOB submission failed: UUID format was 'sprint-046' instead of valid UUID

## Self-Reference Findings

- Applied to autoskill itself: n
- Self-improvements proposed: 0
- Flagged for /improve-autoskill: n

## Proposed Changes

### HIGH Confidence

File: .claude/skills/postgresql/SKILL.md
Section: Project Conventions
Confidence: HIGH
Signal: "We always use PostgreSQL 18, not 17"
Proposed: Add explicit "PostgreSQL 18 ONLY" note
Rationale: User correction indicates version is critical

### MEDIUM Confidence

File: .claude/skills/commit/SKILL.md
Section: Branch Naming
Confidence: MEDIUM
Signal: "Branch names should be sprint-NNN format"
Proposed: Add branch naming convention
Rationale: Repeated twice but may be project-specific

## Summary

- Total signals: 3
- Durable preferences: 2
- Skills to update: postgresql, commit

Apply high confidence changes? [y/n/selective]
```

## GitOps Integration (Sprint 126: Autonomous Skill Evolution)

When autoskill proposals are approved (or auto-committed via Autonomous Write Head),
the system now has "hands" -- it can commit skill changes directly via `GitOperations`.

### How It Works

```
OLD FLOW:  autoskill → proposes text → user copy-pastes into file → user commits
NEW FLOW:  autoskill → proposes text → GitOperations.commit_skill() → done
```

**Backend module:** `backend.sdlc.git_ops.GitOperations`
**MCP tools:** `autoskill_commit_skill`, `autoskill_detect_family`

### Commit Rules

1. **Path scoping (HARD BLOCK):** GitOperations only allows writes to:
   - `.claude/skills/`
   - `.anomalon/skills/`
   Any path outside these directories is rejected with `GitError`.

2. **Confidence gate:** Auto-commit only fires when `confidence >= 0.8`.
   Below that threshold, the proposal is returned as review text.

3. **Self-modification guard:** If the target skill is `autoskill` or
   `improve-autoskill`, `requires_approval` is forced to `True` regardless
   of confidence. This prevents recursive self-amplification.

4. **Commit message format:** `chore(autoskill): [description] (Brier={score})`

### Family Propagation via GitOps

**Rule:** When updating a skill, check for "Family Links" using
`autoskill_detect_family`. If you update the Database skill, you MUST
verify the Migration skill. If you update postgresql, check alembic-migration.

**Family graph** (defined in `backend.sdlc.git_ops.SKILL_FAMILIES`):

| Family | Members |
|--------|---------|
| database | postgresql, alembic-migration, database-config |
| code-quality | lint, code-review, run-tests |
| sprint-workflow | sprint-planning, sprint-review, sprint-execution, sprint-retrospective |
| code-generation | fastapi, pydantic-models, async-patterns |
| meta | autoskill, improve-autoskill, review-skills |
| git | github, ci-cd, commit, code-review |

**Propagation protocol:**

```
WHEN a skill update is committed:
  1. CALL autoskill_detect_family(filepath=<committed path>)
  2. FOR each related skill returned:
     a. READ the related skill file
     b. CHECK if the correction applies (same pattern, same convention)
     c. IF applicable:
        - GENERATE adapted proposal for the related skill
        - SET confidence based on semantic similarity (typically MEDIUM)
        - CALL autoskill_commit_skill() for each propagation target
     d. IF not applicable:
        - LOG: "Family member {slug} checked -- not applicable"
  3. REPORT all propagation actions in the autoskill summary
```

**Circuit breaker:** Maximum 5 family propagation commits per session.
If the limit is reached, queue remaining proposals for next session.

### Integration with Autonomous Write Head

The existing Autonomous Write Head (Brier > 0.85) now routes through GitOps:

```
IF brier_score > 0.85 AND confidence == HIGH AND change_is_additive
   AND target_files == 1 AND target != "autoskill/skill.md":
  CALL autoskill_commit_skill(
    path=<target>,
    content=<proposed content>,
    message="chore(autoskill): auto-apply [desc] (Brier={score})",
    confidence=1.0,
    requires_approval=false
  )
  THEN: CALL autoskill_detect_family(filepath=<target>)
  THEN: Process family propagation if applicable
ELSE:
  CALL autoskill_commit_skill(
    path=<target>,
    content=<proposed content>,
    message="chore(autoskill): [desc]",
    confidence=<actual>,
    requires_approval=true
  )
  PRESENT review output to user
```

**Source:** Sprint 126 -- Autonomous Skill Evolution
"""

ASPECT = Aspect(
    name="autoskill",
    description="Analyze coding sessions to detect corrections and preferences, then propose targeted improvements to Skills used in the session. Use when asked to \"learn from this session\", \"update skills\", or \"remember this pattern\".",
    kind="Skill"
)
