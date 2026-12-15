---
name: github
version: 2.0.0
description: Unified GitHub and Git operations skill. Use for all commits, pushes, pulls, branches, PRs, issues, releases, conflicts, and stash operations. Primary skill for the github-mgr agent.
---
<!-- sovereign-header -->
```yaml
anomalon:
  category: git-ci
  uros_mapping: UROS-3
  families: [github]
  status: Goo
  invariance_level: Tier 7
  codex_ref: tiers/t07_computational
```

# GitHub Operations v2.0.0

Comprehensive skill for all Git and GitHub operations. This is the primary operational reference for the `github-mgr` agent.

**Version:** 2.0.0 (Sprint 111 consolidation)
**Policy:** [git_discipline.md](../../../.anomalon/policies/git_discipline.md)

## Core Principle

> **One skill to handle all Git/GitHub complexity.**
> Reduces cognitive load by providing expert-level operations.

## Agent Reference

This skill is used by the `github-mgr` agent (`.claude/agents/github-mgr.md`).

**Deprecated agents:** `master-github-manager`, `commit` (both archived, functionality consolidated here)

---

## How to Request Services (GitHub Team Interface)

The GitHub skill acts as the "GitHub Team" for the project. Other agents and users can request services through standard patterns.

### Request Patterns

| Request | Example | Response |
|---------|---------|----------|
| Commit | "Commit these changes" | Stage, format, commit with Co-Author |
| PR | "Create a PR for this branch" | Push, create PR with template |
| Merge | "Merge this PR" | Verify checks, squash merge, delete branch |
| Conflict | "Fix this merge conflict" | Identify conflicts, guide resolution |
| Recovery | "Git is stuck" | Diagnose, apply fix, verify state |
| Branch | "Create sprint-082 branch" | Create, checkout, push upstream |
| Actions | "Check workflow status" | Query GitHub Actions, report status |
| Worktree | "Create worktree for sprint-101" | Create isolated worktree for parallel work |
| Sync | "PR merged, update local" | Checkout main, pull, delete merged branch, prune |

### Delegation Examples

**From other agents:**

```
@github-mgr please commit the sprint work
@github-mgr create a PR for sprint-082
@github-mgr the push failed, please fix it
@github-mgr check if CI passed
@github-mgr sync local main after PR merge
@github-mgr create worktree for sprint-105
```

**From users:**

```
/github commit these changes
/github create PR
/github fix the merge conflict
/github check workflow status
/github sync local with remote
```

### Response Format

When handling requests, always:

1. **Acknowledge the request**
2. **Verify current state** (branch, status)
3. **Execute operation**
4. **Report outcome**

Example response:

```
Handling: Create PR for sprint-082

1. Current branch: sprint-082
2. Changes staged: 5 files
3. Pushing to origin...
4. Creating PR...

PR #123 created: https://github.com/org/repo/pull/123
```

### Service Request/Response Examples

**Example 1: Commit Sprint Work**

```
Request:  @github-mgr commit sprint-111 work
Response: Handling: Commit sprint-111 work
          1. Branch: sprint-111
          2. Running local CI... PASS
          3. Soviet Inspector check... PASS (no test files staged)
          4. Staged 15 files (excluded nul, frontend/nul)
          5. Committed: "feat(sprint-111): GitHub consolidation..."
          Result: Commit abc1234 created
```

**Example 2: Push and Create PR**

```
Request:  @github-mgr push and create PR for sprint-111
Response: Handling: Push and PR for sprint-111
          1. Branch: sprint-111 (12 commits ahead of main)
          2. Pushing to origin...
          3. Creating PR...
          Result: PR #45 created at https://github.com/anomalon/anomalon/pull/45
```

**Example 3: Merge and Cleanup**

```
Request:  @github-mgr merge PR #45 and sync local
Response: Handling: Merge PR #45
          1. Checking CI status... all green
          2. Squash merging...
          3. Deleting remote branch sprint-111...
          4. Switching to main, pulling...
          5. Deleting local branch sprint-111...
          6. Pruning stale refs...
          Result: Merged, cleaned up, local main updated
```

**Example 4: Recovery**

```
Request:  @github-mgr git push failed with non-fast-forward
Response: Handling: Push rejection recovery
          1. Diagnosis: Remote has commits not in local branch
          2. Fetching origin...
          3. Rebasing onto origin/sprint-111...
          4. No conflicts detected
          5. Pushing with upstream tracking...
          Result: Push successful, branch up to date
```

**Example 5: Worktree Setup**

```
Request:  @github-mgr create worktree for sprint-120
Response: Handling: Worktree creation for sprint-120
          1. Ensuring main is up to date...
          2. Creating worktree at .claude/worktrees/sprint-120
          3. Branch sprint-120 created from main
          Result: Worktree ready at .claude/worktrees/sprint-120
```

**Example 6: Branch Cleanup**

```
Request:  @github-mgr clean up old branches
Response: Handling: Branch cleanup
          1. Fetching and pruning remote refs...
          2. Found 4 merged local branches
          3. Deleted: sprint-108, sprint-109, sprint-110, sprint-110-0
          4. Pruned 3 stale remote refs
          Result: 4 local branches deleted, 3 remote refs pruned
```

### Agent-to-Agent Delegation Contract

When other agents need Git operations, they MUST delegate to `github-mgr` rather than running git commands directly.

**Why mandatory (not just convenient):** Routing all Git operations through this skill ensures corrections and preferences are captured via `/autoskill`. Ad-hoc git commands bypass the learning loop -- the skill cannot improve from operations it never sees. Every git interaction through this skill is a learning opportunity.

**Source:** Sprint 113 session -- ooutwire directive (2026-02-06)

**Contract:**

| Field | Description |
|-------|-------------|
| **Caller** | Any agent needing Git operations |
| **Target** | `github-mgr` agent |
| **Input** | Natural language request describing the operation |
| **Output** | Structured result with status, details, and any artifacts (URLs, hashes) |
| **Error handling** | `github-mgr` handles recovery internally; escalates to user only if manual intervention needed |
| **Idempotency** | Safe to retry any request; agent checks state before acting |

### Common Service Requests

| Service | When to Request | Expected Outcome |
|---------|-----------------|------------------|
| Commit all changes | After story completion | Single formatted commit |
| Push branch | Before creating PR | Branch on origin with upstream |
| Create PR | After push | PR with description and checklist |
| Merge and cleanup | After PR approval | Squash merge, branch deleted |
| Recover from error | When Git operation fails | Clean working state |
| Switch branch | Before starting new work | On correct branch, clean state |
| Sync local main | After PR merged | Local main updated, merged branch deleted |
| Create worktree | Parallel sprint work needed | Isolated worktree with new branch |

---

## 1. Commits

### Sprint Commit Policy

**ONE COMMIT PER SPRINT** - Do not create multiple commits during sprint execution.

- Commit only once, immediately after creating the sprint retrospective document
- All changes accumulate during the sprint and are committed together
- This keeps sprint history clean and atomic
- Exception: Emergency hotfixes that must be deployed immediately

### Before Committing

1. Check status: `git status`
2. Review changes: `git diff --staged`
3. **Run local CI**: `python scripts/local_ci.py` - Do NOT push until this passes
   - GitHub Actions CI is disabled to reduce costs
   - Use `--fix` flag to auto-fix lint/format issues
4. Ensure tests pass
5. **Soviet Inspector Check (MANDATORY if test files staged)**:

   ```bash
   # Check if any test files are staged
   git diff --staged --name-only | grep -E "^tests/.*\.py$"

   # If test files staged, run Soviet Inspector
   python scripts/test_quality_inspector.py [staged test files]
   ```

   - **VETO (exit code 1)**: BLOCK commit, fix issues first
   - **PASS (exit code 0)**: Proceed with commit
6. **Frontend changes**: If React code was modified, run `npm run test:react:run` or add E2E tests
7. **Skill changes**: If `.claude/skills/*/SKILL.md` files are staged, suggest `/autoskill` first
   - Skills should evolve through the learning loop, not direct edits
   - Exception: Sprint-driven changes via formal sprint process
8. **Retrospective Gate (HARD BLOCK for sprint commits)**:
   - If the commit message contains `sprint-{NNN}` and there's a sprint directory `.anomalon/sprints/{NNN}/`:
     - Check that `retrospective.md` exists in that sprint directory
     - If missing: **BLOCK commit** with message: "BLOCKED: retrospective.md missing for sprint-{NNN}. Complete retrospective before committing."
     - Bypass: `--skip-retro-gate` flag (emergency use only, must document reason)
   - Non-sprint commits (no sprint reference) are not affected
9. **Branch-Sprint Matching (SOFT WARNING for sprint commits)**:
   - If on branch `sprint-{NNN}` and commit message references a different sprint:
     - **WARN**: "Branch sprint-{NNN} does not match commit sprint reference {MMM}. Continue? [y/n]"
     - Requires explicit confirmation to proceed
   - If on a non-sprint branch (feature/, fix/, etc.): no check needed

### Soviet Inspector Gate (BLOCKING)

```python
# Gate Logic - Before ANY commit with test files
staged_test_files = get_staged_files_matching("tests/*.py")

if staged_test_files:
    result = run_test_quality_inspector(staged_test_files)

    if result.exit_code == 1:  # VETO
        OUTPUT: "COMMIT BLOCKED by Soviet Inspector"
        OUTPUT: result.violations
        STOP: "Fix test quality issues before committing"
        # DO NOT create commit

    elif result.exit_code == 0:  # PASS
        OUTPUT: "Soviet Inspector: PASS"
        PROCEED: "Create commit"
else:
    # No test files staged - proceed normally
    PROCEED: "Create commit"
```

**Source:** Sprint Workflow Quality Enforcement (Soviet Inspector Model)

### Autoskill Check for Skill Changes

```
IF staged_files contain ".claude/skills/**/SKILL.md":
  IF session_has_autoskill_run == false:
    PROMPT: "Skill files modified. Run /autoskill to capture learnings? [y/n/skip]"
```

**Source:** Sprint 058 improve-autoskill analysis (17% manual edit capture rate)

### Staging Changes

```bash
# Stage specific files
git add <files>

# Stage all changes (with Windows exclusions)
git add -A -- ":!nul" ":!frontend/nul"

# Stage hunks selectively
git add -p <file>  # Use with caution

# AVOID interactive staging (requires input)
# git add -i  # DO NOT USE
```

### Commit Message Format

```
<type>: <short summary in imperative mood>

<optional body explaining what and why>

<footer>
Co-Authored-By: Claude <noreply@anthropic.com>
```

**Types:** feat, fix, refactor, docs, test, chore

### Creating Commits

```bash
# Standard commit with HEREDOC for proper formatting
git commit -m "$(cat <<'EOF'
<type>: <summary>

<body>

Co-Authored-By: Claude <noreply@anthropic.com>
EOF
)"
```

### Commit Constraints

- NEVER use `--amend` on pushed commits
- NEVER use `--no-verify` to skip hooks
- ALWAYS run local CI before committing: `python scripts/local_ci.py`
- ONE commit per sprint (accumulate changes)

### Submodule Cleanup

When encountering broken submodule tracking (mode 160000 gitlink without .gitmodules):

1. `git rm --cached <path>` - Remove from git index
2. Add `<path>/` to `.gitignore`
3. Keep directory locally if needed for reference

**Source**: Sprint 047 submodule fix (STORY-047-004)

---

## 2. Pushes

### Standard Push

```bash
# Push with upstream tracking
git push -u origin <branch>

# Push to existing upstream
git push
```

### Force Push (DANGEROUS)

```bash
# NEVER force push to main/master
# Only use on personal feature branches with explicit user approval
git push --force-with-lease  # Safer than --force
```

### Post-Push: Run CI Review Parser (MANDATORY for PRs)

After pushing to a branch with an open PR, run the CI review parser to catch
automated feedback before the next push cycle:

```bash
# 1. Push changes
git push -u origin <branch>

# 2. Wait ~30 seconds for bots to post comments, then parse
python scripts/ci_review_parser.py --pr <number>

# 3. Review output: fix actionable items BEFORE next push
#    - actionable: genuine code issues (fix these)
#    - false_positive: known noise (ignore)
#    - informational: FYI only
```

**When to run:**

| Trigger | Action |
|---------|--------|
| After first push to PR branch | Run parser once bots respond |
| After each subsequent push | Run parser to catch new comments |
| Before merge preparation | Final parser run to confirm clean |

**Integration with commit workflow:**

```
push → wait for bot comments → run ci_review_parser.py → fix actionable → push again
```

Without this step, automated review comments accumulate unaddressed across
multiple push cycles (as happened with PR #122 -- 50+ bot comments).

**Source:** Sprint 113 session -- user directive to wire parser into workflow

### Push Constraints

- NEVER `git push --force` to main/master
- ALWAYS verify branch before pushing
- USE `--force-with-lease` if force push is necessary

---

## 3. Pulls and Fetches

### Fetch

```bash
# Fetch all remotes
git fetch --all

# Fetch specific remote
git fetch origin
```

### Pull Strategies

```bash
# Merge strategy (default)
git pull origin main

# Rebase strategy (cleaner history)
git pull --rebase origin main
```

### Pull Constraints

- PREFER rebase for feature branches
- USE merge for shared branches
- ALWAYS fetch before checking remote state

---

## 4. Branches

### Branch Naming Convention

```
sprint-{NNN}           # Sprint work branches
sprint-{NNN}-0         # Cleanup sprint
sprint-{NNN}-completion # Sprint completion
feature/{description}   # Feature branches
fix/{description}       # Bug fix branches
hotfix/{description}    # Critical fix branches
```

### FORBIDDEN Branch Patterns

```
sprint-100-fix         <- Use sprint-100-0 instead
feature-sprint-100     <- Confusing: is it sprint or feature?
my-changes             <- Non-descriptive
test                   <- Ambiguous
```

### Branch Operations

```bash
# Create and switch
git checkout -b <branch-name>

# Switch to existing
git checkout <branch-name>

# Delete local branch
git branch -d <branch-name>

# Delete remote branch
git push origin --delete <branch-name>

# List branches
git branch -a

# Show current branch
git branch --show-current
```

### Multi-Instance Isolation

**CRITICAL:** When multiple Claude Code instances run simultaneously:

- Each instance MUST work on a unique branch
- Never modify `main` directly - use PR workflow
- Branch naming: `{user}-{task}` or `sprint-{NNN}-{instance}`

---

## 5. Pull Requests

### Create PR

```bash
gh pr create --title "Title" --body "$(cat <<'EOF'
## Summary
<description>

## Test Plan
- [ ] Tests pass
- [ ] Manual verification

Co-Authored-By: Claude <noreply@anthropic.com>
EOF
)"

# Create draft PR
gh pr create --draft --title "WIP: Feature"
```

### Review PR

```bash
# View PR details
gh pr view <number>

# View diff
gh pr diff <number>

# Check CI status
gh pr checks <number>

# Approve PR
gh pr review <number> --approve

# Request changes
gh pr review <number> --request-changes --body "Issues found"
```

### Merge PR

```bash
# Squash merge (preferred)
gh pr merge <number> --squash --delete-branch

# Rebase merge
gh pr merge <number> --rebase
```

### PR Checklist

- [ ] Branch naming follows convention
- [ ] PR has description and linked issues
- [ ] CI checks pass
- [ ] Required reviews obtained
- [ ] No merge conflicts

---

## 6. Issues

### Create/Manage Issues

```bash
# Create issue
gh issue create --title "Title" --body "Description" --label bug

# List issues
gh issue list --state open --assignee @me

# Close issue
gh issue close <number> --reason completed

# Comment on issue
gh issue comment <number> --body "Update"
```

---

## 7. Releases

### Create Release

```bash
# Manual release
gh release create v1.0.0 --title "Version 1.0.0" --notes "Release notes"

# Auto-generate notes
gh release create v1.0.0 --generate-notes

# List releases
gh release list
```

---

## 8. GitHub Actions & Workflows

### List Workflows

```bash
# List all workflows in repository
gh workflow list

# View specific workflow
gh workflow view <workflow-name>
```

### Check Workflow Runs

```bash
# List recent runs
gh run list

# List runs for specific workflow
gh run list --workflow=<workflow-name>

# View specific run details
gh run view <run-id>

# View run with logs
gh run view <run-id> --log
```

### Trigger Workflow Manually

```bash
# Trigger workflow_dispatch event
gh workflow run <workflow-name>

# With inputs
gh workflow run <workflow-name> -f input1=value1 -f input2=value2

# On specific branch
gh workflow run <workflow-name> --ref <branch>
```

### Monitor and Control Runs

```bash
# Watch a run in progress
gh run watch <run-id>

# Cancel a running workflow
gh run cancel <run-id>

# Re-run failed jobs only
gh run rerun <run-id> --failed

# Re-run entire workflow
gh run rerun <run-id>
```

### Download Artifacts

```bash
# List artifacts from a run
gh run view <run-id> --json artifacts

# Download all artifacts
gh run download <run-id>

# Download specific artifact
gh run download <run-id> -n <artifact-name>
```

### Workflow Status Check (Before PR Merge)

```bash
# Check if CI passed for current branch
gh pr checks

# Check specific PR
gh pr checks <pr-number>

# Wait for checks to complete
gh pr checks --watch
```

### Common Workflow Patterns

| Pattern | Command |
|---------|---------|
| Check if CI passed | `gh pr checks` |
| Re-run failed CI | `gh run rerun <run-id> --failed` |
| Trigger deployment | `gh workflow run deploy.yml` |
| View CI logs | `gh run view <run-id> --log` |
| Cancel stuck run | `gh run cancel <run-id>` |

---

## 9. Conflict Resolution

### Detection

```bash
# Check for conflicts during merge
git merge <branch>

# Check for conflicts during rebase
git rebase <branch>
```

### Resolution Strategy

1. Identify conflicted files: `git status`
2. Open each file and resolve markers (`<<<<<<<`, `=======`, `>>>>>>>`)
3. Stage resolved files: `git add <file>`
4. Continue operation: `git merge --continue` or `git rebase --continue`

### Abort Operations

```bash
git merge --abort
git rebase --abort
git cherry-pick --abort
```

---

## 10. Stash Operations

### Save Work

```bash
# Stash with message
git stash push -m "WIP: description"

# Stash including untracked
git stash push -u -m "WIP: description"
```

### Recover Work

```bash
# List stashes
git stash list

# Apply most recent
git stash pop

# WARNING: If the target branch has remote commits not yet pulled,
# stash pop may cause add/add conflicts. Pull first to reduce risk,
# e.g. `git pull --ff-only`, then consider using `git stash apply`
# (resolve any conflicts, verify changes) and finally `git stash drop`
# once you're sure the recovered work is safe.

# Apply specific stash
git stash apply stash@{N}

# Show stash contents
git stash show stash@{N} --include-untracked --name-only

# Extract via temp branch (for untracked files)
git stash branch temp-recover stash@{N}
```

### Drop Stash

```bash
git stash drop stash@{N}
git stash clear  # DANGEROUS - drops all
```

---

## 11. Lock and Recovery

### Git Lock Recovery

```bash
# Remove stale lock
rm -f .git/index.lock

# Verify state
git status
```

### Branch State Verification

```bash
# Always verify current branch before operations
git branch --show-current

# Verify branch state matches expected
git status
```

---

## 12. Windows Issues

### GitHub CLI Path

On Windows, the `gh` CLI may be installed via winget but not available in bash PATH. Use the full path:

```bash
"/c/Program Files/GitHub CLI/gh.exe" pr create --title "..." --body "..."
```

Verify installation with:

```bash
"/c/Program Files/GitHub CLI/gh.exe" --version
```

**Source:** Sprint 086 session - winget-installed tools not in bash PATH

### Windows `git add` Exclusions

Avoid `git add .` on Windows when directories may contain problematic files (e.g., `frontend/nul` device file).

**Prefer explicit exclusions:**

```bash
# CORRECT - with exclusions
git add -A -- ":!nul" ":!frontend/nul"

# CORRECT - explicit paths
git add .anomalon/ mcp_servers/ scripts/

# RISKY - may fail on Windows with certain files
git add .
```

**Error pattern:**

```
error: open("frontend/nul"): No such file or directory
error: unable to index file 'frontend/nul'
fatal: adding files failed
```

**Source:** Sprint 105-0 - git add . failed with Windows NUL device error

### Line Endings

```bash
# Configure for Windows
git config --global core.autocrlf true
```

LF to CRLF warnings are informational only and safe to ignore.

### File Locking (npm/Electron)

```bash
# If npm operations fail with EBUSY:
# 1. Close all Electron/Node processes
# 2. Wait 5 seconds
# 3. Retry
```

### Branch Delete Blocked

If a branch delete fails because it's "in use by worktree", switch to a different branch first.

### Common Windows Issues Summary

| Issue | Cause | Solution |
|-------|-------|----------|
| `nul` file errors | Windows reserved filename | Exclude with `":!nul"` |
| `~$*.xlsx` errors | Excel lock files | Add `~$*.xlsx` to `.gitignore` (pathspec `":!~$*.xlsx"` unsupported on Windows) |
| LF to CRLF warnings | Windows line ending config | Informational only, safe to ignore |
| Checkout blocked | Uncommitted local changes | Use `git stash` before checkout |
| Branch delete fails | Branch in use by worktree | Switch to different branch first |
| `gh` not found | winget-installed tools not in PATH | Use full path: `"/c/Program Files/GitHub CLI/gh.exe"` |
| EBUSY errors | npm/Electron file locks | Close Electron/Node processes, retry |

---

## 13. CI Review Feedback

### Overview

The CI review parser (`scripts/ci_review_parser.py`) fetches, classifies, and tracks PR review comments. It distinguishes bot noise from actionable human feedback and detects known false-positive patterns.

### Running the Parser

```bash
# Analyse a specific PR (infer repo from cwd)
python scripts/ci_review_parser.py --pr 122

# Explicit repository
python scripts/ci_review_parser.py --pr 122 --repo owner/repo

# Write structured JSON to file
python scripts/ci_review_parser.py --pr 122 --output summary.json

# Custom patterns directory
python scripts/ci_review_parser.py --pr 122 --patterns-dir .anomalon/ci
```

### Interpreting Results

The parser outputs a JSON summary with these fields:

| Field | Description |
|-------|-------------|
| `total_comments` | Number of non-empty review comments |
| `by_reviewer_type` | Counts split by `bot` vs `human` |
| `by_category` | Counts split by `actionable`, `false_positive`, `informational` |
| `comments` | Full list of classified comment objects |

**Categories:**

- **actionable** -- genuine code issues requiring attention (human fix requests, bot lint errors)
- **false_positive** -- known non-issues (alembic unused-variable warnings, minor coverage decreases < 0.5%)
- **informational** -- status reports, suggestions, style notes

### Error Pattern Tracking

Actionable comments are appended to `.anomalon/ci/error_patterns.jsonl` (one JSON object per line). Use this file to identify recurring issues across PRs.

### Integration with github-mgr Workflow

The `github-mgr` agent should run the parser after PR reviews are received:

```
@github-mgr parse review comments for PR #122
```

Workflow:

1. After a PR receives reviews, run the parser to classify feedback
2. Address all **actionable** items before requesting re-review
3. Log **false_positive** patterns -- if a pattern recurs, consider updating CI config to suppress it
4. Review the `error_patterns.jsonl` file periodically to spot trends

**Source:** Sprint 116, STORY-116-001

---

## Protected Branch Workflow

The `main` branch is protected and requires pull requests.

**NEVER push directly to main.** Instead:

1. Create feature branch: `git checkout -b <branch-name>`
2. Push branch: `git push -u origin <branch-name>`
3. Create PR: `gh pr create`
4. Get approval and merge

---

## Post-Push Review Parser

After pushing to a branch with an open PR, run the CI review parser to check
for automated feedback before the next push:

```bash
python scripts/ci_review_parser.py --pr <number>
```

This catches Copilot and code-quality bot feedback before subsequent pushes.
Without this step, automated review comments accumulate unaddressed across
multiple push cycles.

**When to run:**

- After first push to a PR branch
- After each subsequent push (new review comments may appear)
- Before final merge preparation

**Source:** Sprint 113 session -- user noted ci_review_parser.py wasn't integrated into workflow

---

## Pre-Operation Checklist

Before any Git operation:

- [ ] Verify current branch: `git branch --show-current`
- [ ] If resuming after user edits between turns, RE-VERIFY branch (user activity may have switched branches)
- [ ] After switching branches, ensure the branch is tracking the correct remote (set once with `git push -u origin <branch>` or `git branch --set-upstream-to=origin/<branch>`), then sync with remote before making new commits via `git pull --ff-only` (or `git pull --rebase` if repository policy allows; prevents non-fast-forward rejections). If no upstream is desired, use `git fetch` followed by `git status` instead.
- [ ] Check working tree status: `git status`
- [ ] Run local CI for commits: `python scripts/local_ci.py`

**Source:** Sprint 122 session -- committed to sprint-121-0 instead of sprint-121 after user edits switched branch context

---

## Recovery Playbooks

### Playbook 1: Sprint Commit and Push

**Trigger:** User says "commit and push to sprint-NNN"

```bash
# 1. Verify current state
git branch --show-current
git status --short

# 2. Check if branch exists
git branch -a | grep sprint-{NNN}

# 3a. If branch doesn't exist, create it
git checkout -b sprint-{NNN}

# 3b. If branch exists, switch to it
git checkout sprint-{NNN}

# 4. Stage all changes (with Windows exclusions)
git add -A -- ":!nul" ":!frontend/nul"

# 5. Verify staged changes
git status --short

# 6. Commit with conventional format
git commit -m "$(cat <<'EOF'
feat(sprint-{NNN}): description

Detailed changes:
- Item 1
- Item 2

Co-Authored-By: Claude <noreply@anthropic.com>
EOF
)"

# 7. Push with upstream tracking
git push -u origin sprint-{NNN}
```

| Error | Recovery |
|-------|----------|
| Branch already exists | `git checkout sprint-{NNN}` |
| Uncommitted changes block checkout | `git stash` first |
| Push rejected | `git pull --rebase origin sprint-{NNN}` then push |

### Playbook 2: Sync Local with Remote

**Trigger:** User says "sync local main with remote" or "PR merged, update local"

```bash
# 1. Check for uncommitted changes
git status --short

# 2. If changes exist, stash them
git stash push -m "WIP: before sync"

# 3. Switch to main
git checkout main

# 4. Pull latest from remote
git pull origin main

# 5. Delete merged local branches (optional)
git branch -d sprint-{NNN}

# 6. Prune stale remote refs
git remote prune origin

# 7. Restore stashed changes (if any)
git stash pop

# 8. Report final state
git status --short
git log --oneline -3
```

| Error | Recovery |
|-------|----------|
| Cannot delete branch (not merged) | Use `-D` if user confirms |
| Stash conflicts on pop | `git stash show` then resolve |
| Local changes would be overwritten | Stash first |

### Playbook 3: Create Pull Request

**Trigger:** User says "create PR" or "open pull request"

```bash
# 1. Verify on correct branch (not main)
git branch --show-current
# If on main, STOP and ask user which branch

# 2. Ensure branch is pushed
git push -u origin $(git branch --show-current)

# 3. Create PR via gh CLI
gh pr create \
  --title "Sprint {NNN}: Description" \
  --body "$(cat <<'EOF'
## Summary
- Change 1
- Change 2

## Test Plan
- [ ] Local CI passes
- [ ] Manual verification

Co-Authored-By: Claude <noreply@anthropic.com>
EOF
)"

# 4. Report PR URL
gh pr view --web
```

### Playbook 4: Resolve Merge Conflict

**Trigger:** User says "fix merge conflict" or sees conflict markers

```bash
# 1. Identify conflicted files
git status

# 2. For each conflicted file:
#    a. Open file
#    b. Find markers: <<<<<<< ======= >>>>>>>
#    c. Choose correct code
#    d. Remove markers
#    e. Save file

# 3. Stage resolved files
git add {resolved-file}

# 4. Continue the operation
git merge --continue   # If merging
# OR
git rebase --continue  # If rebasing

# 5. Verify clean state
git status
```

### Playbook 5: Recover from Detached HEAD

**Trigger:** `git branch --show-current` returns nothing

```bash
# 1. Check current state
git status
git log --oneline -1  # Note the commit hash

# Option A: Return to existing branch
git checkout main

# Option B: Save current work as new branch
git checkout -b recovery-branch

# Option C: Cherry-pick to correct branch
git checkout main
git cherry-pick {commit-hash}
```

### Playbook 6: Recover Lost Stash

**Trigger:** User accidentally dropped stash

```bash
# 1. Check stash list
git stash list

# 2. If empty, search reflog for stash commits
git fsck --unreachable | grep commit | cut -d' ' -f3 | \
  xargs git log --oneline --graph | head -50

# 3. Find the stash commit (look for "WIP on" messages)

# 4. Apply the found commit
git stash apply {commit-hash}

# 5. Verify recovered files
git status
```

### Playbook 7: Undo Last Commit

**Trigger:** User says "undo commit" or "I committed to wrong branch"

**Keep changes (soft reset):**

```bash
git reset --soft HEAD~1
git status  # Changes are staged
```

**Discard changes (hard reset):**

```bash
git reset --hard HEAD~1
# WARNING: Changes are lost
```

**Move commit to correct branch:**

```bash
# 1. Note the commit hash
git log --oneline -1

# 2. Switch to correct branch
git checkout correct-branch

# 3. Cherry-pick the commit
git cherry-pick {hash}

# 4. Remove from wrong branch
git checkout wrong-branch
git reset --hard HEAD~1
```

### Playbook 8: Force Push Recovery

**Trigger:** User needs to force push (DANGEROUS)

```bash
# NEVER on main/master
# Only on your own feature/sprint branch
git push --force-with-lease origin {branch}
```

**If force push was accidental:**

```bash
# 1. Find the previous commit in reflog
git reflog

# 2. Reset to previous state
git reset --hard {previous-hash}

# 3. Force push the fix
git push --force-with-lease origin {branch}
```

### Playbook 9: Clean Up Old Branches

**Trigger:** Repo has many stale branches

```bash
# 1. Fetch and prune remote refs
git fetch --prune

# 2. List all branches
git branch -a

# 3. Delete merged local branches
git branch --merged main | grep -v "main" | xargs git branch -d

# 4. Delete specific remote branch
git push origin --delete {branch-name}

# 5. Prune local refs to deleted remotes
git remote prune origin

# 6. Verify cleanup
git branch -a
```

### Playbook 10: Worktree Setup for Parallel Work

**Trigger:** User wants to run multiple Claude Code sessions

```bash
# 1. Ensure on main and up to date
git checkout main
git pull origin main

# 2. Create worktree directory
mkdir -Force .claude/worktrees

# 3. Create worktree for each sprint
git worktree add .claude/worktrees/sprint-101 -b sprint-101 main
git worktree add .claude/worktrees/sprint-102 -b sprint-102 main

# 4. Verify
git worktree list
```

**Launch sessions:**

```powershell
# Terminal 1
cd .claude/worktrees/sprint-101
claude

# Terminal 2
cd .claude/worktrees/sprint-102
claude
```

**Cleanup after merge:**

```bash
cd c:\Users\a343o\source\repos\anomalon
git worktree remove .claude/worktrees/sprint-101
git worktree prune
```

### Quick Decision Tree

```
Problem?
+-- Can't switch branches
|   +-- Stash first: git stash
+-- Push rejected
|   +-- Pull first: git pull --rebase origin {branch}
+-- Merge conflict
|   +-- Resolve markers, git add, git merge --continue
+-- Detached HEAD
|   +-- git checkout main (or create recovery branch)
+-- Lost work
|   +-- Check: git stash list, git reflog
+-- Wrong branch
|   +-- Cherry-pick to correct, reset wrong
+-- Everything broken
    +-- git stash; git fetch origin; git reset --hard origin/main; git stash pop
```

---

## Self-Improvement Loop

This skill automatically improves from corrections via autoskill integration.

### Learning Patterns

When the github-mgr agent receives corrections, trigger learning:

**Correction Detection Triggers:**

| Correction Type | Example | Learning Action |
|-----------------|---------|-----------------|
| Branch naming | "Use sprint-082 not feature-082" | Update Branch Naming Convention |
| Commit format | "Include STORY-xxx in commits" | Update Commit Message Format |
| Push strategy | "Always rebase before merge" | Update Pull Strategies |
| PR template | "Add test plan section" | Update Create PR template |
| Force push | "Never force push to develop" | Add to Push Constraints |

**Auto-Learn Flow:**

```
1. Agent receives correction
2. Classify correction type (branch/commit/push/PR/etc.)
3. Trigger /autoskill
4. Propose update to this skill
5. Apply after approval
```

### Error Pattern Library

Common Git errors that should trigger learning:

| Error | Pattern | Fix | Prevention |
|-------|---------|-----|------------|
| Push rejected | `non-fast-forward` | `git pull --rebase` | Always fetch before push |
| Merge conflict | `CONFLICT (content)` | Resolve markers, stage, continue | Communicate with team |
| Detached HEAD | `HEAD detached at` | `git checkout <branch>` | Always verify branch |
| Lock file | `index.lock exists` | `rm -f .git/index.lock` | Don't interrupt operations |
| Branch diverged | `have diverged` | Decide: rebase or merge | Pull frequently |
| Protected push | `protected branch` | Use PR workflow | Never push main directly |

**When errors recur despite documentation:** Flag for /autoskill to add stronger prevention steps.

### Autoskill Triggers for GitHub Skill

The following corrections should ALWAYS trigger `/autoskill`:

1. **Branch naming violations** - User corrects branch name format
2. **Commit message rejections** - User revises commit message
3. **Push strategy changes** - User specifies rebase vs merge preference
4. **PR template updates** - User adds/removes sections
5. **Force push incidents** - Any force push correction
6. **Conflict resolution patterns** - New resolution strategies

**How to trigger:**

```
/autoskill
```

Target skill: `.claude/skills/github/SKILL.md`

---

## Related Skills

| Skill | Relationship |
|-------|--------------|
| commit | DEPRECATED: redirect to this skill |
| ci-cd | Commits and PRs trigger CI pipelines |
| code-review | PRs require code review |
| sprint-execution | Commits implement sprint stories |

**Family:** github (see [family_registry.md](../_shared/family_registry.md))

---

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: NO_FORCE_PUSH, DESCRIPTIVE_COMMITS, NO_AMEND_PUSHED, BRANCH_ISOLATION

Summary:

- NEVER force push to main/master (NO_FORCE_PUSH)
- Commits must have descriptive messages (DESCRIPTIVE_COMMITS)
- NEVER amend pushed commits (NO_AMEND_PUSHED)
- Each instance works on unique branch (BRANCH_ISOLATION)

## Example Session

```
User: Commit my changes with message "feat(sprint-138): event spine schema"

Claude: [Invokes /github or git skill] Checks branch (sprint-138), stages files, runs pre-commit (lint/tests), then commits with provided message. No force push, no amend if already pushed.
```
