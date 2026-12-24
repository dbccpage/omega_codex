# [ARCHIVED] STATUS: COMPLETE
# Verified on: 2026-02-07
# Outcome: GitOps and TaskRouter are operational. Family propagation detection, confidence evaluation, and circuit breaker safety rails implemented.

---

# Sprint 127 Plan: "Autonomous Skill Evolution"

**Date:** 2026-02-07
**Branch:** `sprint-127`
**Points:** 21
**Objectives:** O1 (Autoskill Autonomy) + O2 (Family Propagation)

---

## Sprint Goal

> Enable the Autoskill agent to autonomously detect skill family relationships, commit high-confidence changes to `.claude/skills/`, and synchronize with the remote repository—creating a self-improving skill ecosystem.

---

## Architecture Decision Record

### ADR-127-001: GitOperations Class for Autoskill Agent

**Context:**
The Autoskill agent currently proposes skill updates but requires manual approval and manual git operations. To accelerate skill evolution while maintaining quality, we need an autonomous commit/push capability with appropriate guardrails.

**Decision:**
Design a `GitOperations` class that:
1. Detects Family Propagation opportunities (changes to one skill trigger updates to related skills)
2. Automatically commits changes to `.claude/skills/` when confidence exceeds threshold
3. Pushes changes to remote repository for Local↔Remote state synchronization

**Rationale:**
- Family propagation prevents drift between related skills (e.g., database skill changes should propagate to migration skill)
- High-confidence autonomous commits reduce manual overhead while maintaining quality
- Remote sync ensures all Claude Code instances see the latest skill updates

**Constraints:**
- APPROVAL_REQUIRED for `autoskill/SKILL.md` edits (prevent self-referential recursion)
- Maximum 3 auto-commits per session (circuit breaker)
- Delegate to `/github` skill (no direct git commands)

---

## Stories

| Story | Points | Priority | Description |
|-------|--------|----------|-------------|
| STORY-127-001 | 8 | P0 | Design and implement `GitOperations` class |
| STORY-127-002 | 5 | P0 | Family Propagation detection algorithm |
| STORY-127-003 | 3 | P1 | Confidence threshold evaluation |
| STORY-127-004 | 3 | P1 | Remote sync and push workflow |
| STORY-127-005 | 2 | P2 | Circuit breaker and safety rails |

---

## Story Details

### STORY-127-001: GitOperations Class Design (8 pts, P0)

**As an** Autoskill agent
**I want** a `GitOperations` class to manage skill file commits
**So that** high-confidence skill updates are automatically persisted

**New files:**
- `backend/engines/git_operations.py` -- Core GitOperations class
- `tests/test_git_operations.py` -- Unit tests

**Class Design:**

```python
from dataclasses import dataclass, field
from typing import Protocol, Sequence
from enum import Enum
import asyncio

class CommitResult(Enum):
    SUCCESS = "success"
    BLOCKED_BY_APPROVAL = "blocked_by_approval"
    BLOCKED_BY_CIRCUIT_BREAKER = "blocked_by_circuit_breaker"
    FAILED = "failed"

@dataclass(frozen=True)
class SkillChange:
    """Represents a proposed change to a skill file."""
    skill_path: str           # e.g., ".claude/skills/postgresql/SKILL.md"
    old_content: str          # For diff generation
    new_content: str          # Updated content
    signal_type: str          # e.g., "correction", "linter", "tool_rejection"
    confidence: float         # 0.0 to 1.0
    rationale: str            # Why this change was proposed
    family_propagation: bool  # True if triggered by family member change

@dataclass(frozen=True)
class PropagationTarget:
    """A skill identified for family propagation."""
    skill_name: str
    family: str               # e.g., "database", "code-quality"
    propagation_pattern: str  # e.g., "constraint_sync", "version_bump"

@dataclass(frozen=True)
class CommitOutcome:
    """Result of a commit operation."""
    result: CommitResult
    commit_hash: str | None
    files_committed: tuple[str, ...]
    brier_score: float | None  # Tracked for calibration
    message: str

@dataclass
class GitOperationsConfig:
    """Configuration for GitOperations behavior."""
    confidence_threshold: float = 0.80
    max_commits_per_session: int = 3
    require_approval_for_self: bool = True  # autoskill/SKILL.md
    family_registry_path: str = ".claude/skills/_shared/family_registry.md"
    dry_run: bool = False

class GitOperationsProtocol(Protocol):
    """Abstract interface for git operations."""

    async def detect_propagation_targets(
        self,
        changed_skill: str
    ) -> Sequence[PropagationTarget]:
        """Identify skills that should receive propagated changes."""
        ...

    async def evaluate_confidence(
        self,
        change: SkillChange
    ) -> tuple[bool, float]:
        """
        Evaluate if change meets confidence threshold.
        Returns (should_auto_commit, brier_score_estimate).
        """
        ...

    async def commit_skill_changes(
        self,
        changes: Sequence[SkillChange],
        batch_related: bool = True
    ) -> CommitOutcome:
        """
        Commit skill changes, batching family members together.
        Delegates to /github skill for actual git operations.
        """
        ...

    async def push_to_remote(
        self,
        commit_hash: str
    ) -> bool:
        """Push committed changes to remote repository."""
        ...

    async def sync_local_remote_state(self) -> bool:
        """Ensure local and remote are synchronized."""
        ...


class GitOperations:
    """
    Manages autonomous skill file commits for Autoskill agent.

    Key Responsibilities:
    1. Family Propagation - detect when skill changes should cascade
    2. Confidence Evaluation - apply 0.80 threshold for auto-commits
    3. Git Delegation - route all operations through /github skill
    4. Circuit Breaker - enforce max commits per session
    """

    def __init__(self, config: GitOperationsConfig | None = None):
        self.config = config or GitOperationsConfig()
        self._commit_count: int = 0
        self._family_registry: dict[str, list[str]] = {}
        self._loaded: bool = False

    async def _load_family_registry(self) -> None:
        """Parse family_registry.md to build skill→family mappings."""
        # Implementation: Parse Python dict structure from markdown
        # Populate self._family_registry
        self._loaded = True

    async def detect_propagation_targets(
        self,
        changed_skill: str
    ) -> Sequence[PropagationTarget]:
        """
        Given a changed skill, identify all family members that may
        need corresponding updates.

        Algorithm:
        1. Look up changed_skill in family registry
        2. For each family the skill belongs to:
           a. Get all other members of that family
           b. Determine propagation pattern based on change type
        3. Return list of PropagationTarget objects

        Example:
            changed_skill = "postgresql"
            → families = ["database"]
            → targets = [
                PropagationTarget("alembic-migration", "database", "constraint_sync"),
                PropagationTarget("sqlalchemy-orm", "database", "constraint_sync"),
                PropagationTarget("database-config", "database", "constraint_sync"),
              ]
        """
        if not self._loaded:
            await self._load_family_registry()

        targets: list[PropagationTarget] = []

        # Find all families containing this skill
        skill_families = [
            family for family, members in self._family_registry.items()
            if changed_skill in members
        ]

        for family in skill_families:
            for member in self._family_registry[family]:
                if member != changed_skill:
                    targets.append(PropagationTarget(
                        skill_name=member,
                        family=family,
                        propagation_pattern=self._infer_pattern(family)
                    ))

        return targets

    def _infer_pattern(self, family: str) -> str:
        """Infer propagation pattern based on family type."""
        patterns = {
            "database": "constraint_sync",
            "sprint-workflow": "blob_format_sync",
            "code-quality": "threshold_sync",
            "governance": "evidence_requirement_sync",
            "testing": "assertion_pattern_sync",
            "meta": "self_reference_sync",
        }
        return patterns.get(family, "generic_sync")

    async def evaluate_confidence(
        self,
        change: SkillChange
    ) -> tuple[bool, float]:
        """
        Determine if change confidence exceeds threshold for auto-commit.

        Confidence Threshold: 0.80 (configurable)

        Note on Brier Scores:
        - Brier score = (prediction - outcome)²
        - Range: 0.0 (perfect) to 1.0 (worst)
        - A 0.80 CONFIDENCE translates to potential Brier scores of:
          - 0.04 if correct (excellent)
          - 0.64 if incorrect (critical)

        This method evaluates CONFIDENCE, not Brier score directly.
        Brier score is tracked post-hoc for calibration feedback.
        """
        should_commit = change.confidence >= self.config.confidence_threshold

        # Block autoskill/SKILL.md self-edits
        if self.config.require_approval_for_self:
            if "autoskill/SKILL.md" in change.skill_path:
                should_commit = False

        # Estimate Brier score (assuming success for planning)
        brier_estimate = (1.0 - change.confidence) ** 2

        return (should_commit, brier_estimate)

    async def commit_skill_changes(
        self,
        changes: Sequence[SkillChange],
        batch_related: bool = True
    ) -> CommitOutcome:
        """
        Commit skill changes, respecting circuit breaker and batching.

        Batching Rules:
        - Family members changed together → single commit
        - Unrelated changes → separate commits

        Commit Message Format:
            chore(autoskill): [description]

            Captures [signal_type]: [details]

            - [skill_file]: [change_summary]
            - [skill_file]: [change_summary]

            Confidence: [avg_confidence]

            Co-Authored-By: Claude <noreply@anthropic.com>
        """
        # Circuit breaker check
        if self._commit_count >= self.config.max_commits_per_session:
            return CommitOutcome(
                result=CommitResult.BLOCKED_BY_CIRCUIT_BREAKER,
                commit_hash=None,
                files_committed=(),
                brier_score=None,
                message=f"Circuit breaker: max {self.config.max_commits_per_session} commits reached"
            )

        # Evaluate all changes
        approved_changes: list[SkillChange] = []
        for change in changes:
            should_commit, _ = await self.evaluate_confidence(change)
            if should_commit:
                approved_changes.append(change)
            elif "autoskill/SKILL.md" in change.skill_path:
                return CommitOutcome(
                    result=CommitResult.BLOCKED_BY_APPROVAL,
                    commit_hash=None,
                    files_committed=(),
                    brier_score=None,
                    message="autoskill/SKILL.md requires manual approval"
                )

        if not approved_changes:
            return CommitOutcome(
                result=CommitResult.BLOCKED_BY_APPROVAL,
                commit_hash=None,
                files_committed=(),
                brier_score=None,
                message="No changes met confidence threshold"
            )

        if self.config.dry_run:
            return CommitOutcome(
                result=CommitResult.SUCCESS,
                commit_hash="DRY_RUN",
                files_committed=tuple(c.skill_path for c in approved_changes),
                brier_score=None,
                message="Dry run - no actual commit"
            )

        # Delegate to /github skill for actual commit
        # This is a placeholder - actual implementation would invoke the skill
        commit_hash = await self._delegate_to_github_skill(approved_changes)

        self._commit_count += 1

        avg_confidence = sum(c.confidence for c in approved_changes) / len(approved_changes)
        avg_brier = (1.0 - avg_confidence) ** 2

        return CommitOutcome(
            result=CommitResult.SUCCESS,
            commit_hash=commit_hash,
            files_committed=tuple(c.skill_path for c in approved_changes),
            brier_score=avg_brier,
            message=f"Committed {len(approved_changes)} skill changes"
        )

    async def _delegate_to_github_skill(
        self,
        changes: Sequence[SkillChange]
    ) -> str:
        """
        Invoke /github skill to perform actual git operations.

        Per CLAUDE.md: "All Git/GitHub operations MUST go through
        the /github skill (or github-mgr agent)."
        """
        # Build commit message
        files_list = "\n".join(f"- {c.skill_path}: {c.rationale[:50]}" for c in changes)
        avg_confidence = sum(c.confidence for c in changes) / len(changes)

        commit_message = f"""chore(autoskill): autonomous skill updates (Confidence={avg_confidence:.2f})

Captures {changes[0].signal_type}: family propagation

{files_list}

Co-Authored-By: Claude <noreply@anthropic.com>"""

        # Actual invocation would use Skill tool or MCP
        # Return placeholder hash
        return "abc1234"

    async def push_to_remote(self, commit_hash: str) -> bool:
        """
        Push committed changes to remote repository.

        Ensures Local↔Remote state synchronization.
        Delegates to /github skill.
        """
        # Delegate to /github skill
        # Placeholder implementation
        return True

    async def sync_local_remote_state(self) -> bool:
        """
        Verify local and remote are synchronized.

        Steps:
        1. git fetch origin
        2. Compare local HEAD with origin/branch
        3. If diverged, alert (don't force push)
        """
        # Placeholder - actual implementation via /github skill
        return True
```

**Acceptance Criteria:**
- [ ] `GitOperations` class with all methods defined
- [ ] `GitOperationsConfig` dataclass for configuration
- [ ] `SkillChange`, `PropagationTarget`, `CommitOutcome` dataclasses
- [ ] Protocol interface `GitOperationsProtocol` for testing
- [ ] Delegation to `/github` skill (no direct git commands)
- [ ] Registered in `backend/engines/__init__.py`

**Test Requirements:**
- [ ] `tests/test_git_operations.py`, minimum 12 tests
- [ ] **Assertion quality criteria:**
  - [ ] `detect_propagation_targets` returns correct family members
  - [ ] `evaluate_confidence` respects 0.80 threshold
  - [ ] `evaluate_confidence` blocks autoskill/SKILL.md edits
  - [ ] `commit_skill_changes` respects circuit breaker
  - [ ] `commit_skill_changes` batches family members
  - [ ] Commit message format matches specification

**Estimate:** 8 pts, Medium-High

---

### STORY-127-002: Family Propagation Detection (5 pts, P0)

**As an** Autoskill agent
**I want** to detect when a skill change should propagate to related skills
**So that** skill families stay synchronized

**Family Registry Integration:**

The family registry at `.claude/skills/_shared/family_registry.md` contains:

```python
FAMILY_REGISTRY = {
    "database": ["postgresql", "alembic-migration", "sqlalchemy-orm", "database-config"],
    "code-quality": ["lint", "code-review", "frontend-code-review", "run-tests", ...],
    "sprint-workflow": ["sprint-planning", "sprint-review", "sprint-execution", ...],
    "meta": ["autoskill", "improve-autoskill", "symmetry-hunter", ...],
    # ... 15 families total
}
```

**Propagation Patterns:**

| Family | Pattern | Example Trigger |
|--------|---------|-----------------|
| database | constraint_sync | PostgreSQL version bump → propagate to alembic-migration |
| code-quality | threshold_sync | lint severity change → propagate to code-review |
| sprint-workflow | blob_format_sync | BLOB v6.2 format change → propagate to all members |
| meta | self_reference_sync | autoskill learns new signal → update symmetry-hunter |

**Algorithm:**

```python
async def propagate_to_family(
    source_skill: str,
    change_type: str,
    change_content: str
) -> list[SkillChange]:
    """
    Given a change to source_skill, generate changes for family members.

    Steps:
    1. Parse family_registry.md to get FAMILY_REGISTRY dict
    2. Find all families containing source_skill
    3. For each family, apply propagation pattern
    4. Generate SkillChange objects for each target
    """
    targets = await git_ops.detect_propagation_targets(source_skill)

    changes = []
    for target in targets:
        if target.propagation_pattern == "constraint_sync":
            # Find matching constraint section in target skill
            # Apply same constraint update
            change = generate_constraint_propagation(target, change_content)
            changes.append(change)

    return changes
```

**Acceptance Criteria:**
- [ ] Family registry parser extracts all 15 families
- [ ] `detect_propagation_targets` handles multi-family membership
- [ ] Propagation patterns mapped to family types
- [ ] Generated changes include `family_propagation=True` flag

**Estimate:** 5 pts, Medium

---

### STORY-127-003: Confidence Threshold Evaluation (3 pts, P1)

**As an** Autoskill agent
**I want** to evaluate change confidence against the 0.80 threshold
**So that** only high-quality changes are auto-committed

**Confidence Sources:**

| Signal Type | Base Confidence | Adjustment Factors |
|-------------|-----------------|-------------------|
| Explicit correction | 0.90 | +0.05 if user confirmed |
| Passive rejection | 0.75 | +0.10 if reverted twice |
| Tool rejection | 0.85 | +0.05 if specific command blocked |
| Linter fix | 0.95 | (rarely wrong) |
| PR feedback | 0.70 | +0.10 if from human reviewer |

**Brier Score Calibration:**

The system tracks actual outcomes to calibrate confidence estimates:

```python
@dataclass
class ConfidenceCalibration:
    """Track prediction vs. outcome for calibration."""
    skill_path: str
    predicted_confidence: float
    actual_outcome: bool  # True if change was correct
    brier_score: float    # (predicted - outcome)²
    timestamp: datetime
```

**Threshold Logic:**

```python
CONFIDENCE_THRESHOLD = 0.80

def should_auto_commit(change: SkillChange) -> bool:
    # Base threshold check
    if change.confidence < CONFIDENCE_THRESHOLD:
        return False

    # Always require approval for self-edits
    if "autoskill/SKILL.md" in change.skill_path:
        return False

    # Family propagation gets slight penalty (cascade risk)
    if change.family_propagation:
        effective_threshold = CONFIDENCE_THRESHOLD + 0.05
        if change.confidence < effective_threshold:
            return False

    return True
```

**Acceptance Criteria:**
- [ ] Threshold evaluation at 0.80
- [ ] autoskill/SKILL.md always blocked
- [ ] Family propagation gets +0.05 penalty
- [ ] Brier score tracked for calibration feedback

**Estimate:** 3 pts, Low-Medium

---

### STORY-127-004: Remote Sync and Push Workflow (3 pts, P1)

**As an** Autoskill agent
**I want** to push skill changes to the remote repository
**So that** all Claude Code instances see the latest skills

**Sync Workflow:**

```
1. Commit skill changes (via /github skill)
2. Verify clean working tree
3. Push to current branch
4. Verify push success
5. Emit sync event for telemetry
```

**Integration with /github Skill:**

Per CLAUDE.md directive, all git operations route through `/github`:

```python
async def push_workflow(commit_hash: str) -> bool:
    """
    Push committed changes to remote.

    Uses /github skill playbook #3: "Create Pull Request"
    or direct push if on feature branch.
    """
    # 1. Invoke /github skill for push
    result = await invoke_github_skill("push", {
        "branch": await get_current_branch(),
        "commit": commit_hash
    })

    # 2. Verify remote state
    if result.success:
        await verify_remote_has_commit(commit_hash)

    return result.success
```

**Acceptance Criteria:**
- [ ] Push workflow delegates to /github skill
- [ ] Verify push success before returning
- [ ] Handle push failures gracefully
- [ ] Emit events for telemetry

**Estimate:** 3 pts, Low-Medium

---

### STORY-127-005: Circuit Breaker and Safety Rails (2 pts, P2)

**As a** system operator
**I want** safety limits on autonomous commits
**So that** runaway automation is prevented

**Safety Rails:**

| Rail | Limit | Purpose |
|------|-------|---------|
| max_commits_per_session | 3 | Prevent runaway loops |
| require_approval_for_self | True | No autoskill self-modification |
| dry_run | False | Test mode without actual commits |
| cooldown_between_commits | 30s | Rate limiting |

**Circuit Breaker States:**

```python
class CircuitBreakerState(Enum):
    CLOSED = "closed"      # Normal operation
    HALF_OPEN = "half_open"  # Testing after failure
    OPEN = "open"          # Blocking all commits

class CircuitBreaker:
    def __init__(self, max_failures: int = 2):
        self.state = CircuitBreakerState.CLOSED
        self.failure_count = 0
        self.max_failures = max_failures

    def record_failure(self) -> None:
        self.failure_count += 1
        if self.failure_count >= self.max_failures:
            self.state = CircuitBreakerState.OPEN

    def can_proceed(self) -> bool:
        return self.state != CircuitBreakerState.OPEN
```

**Acceptance Criteria:**
- [ ] Circuit breaker with 3 states
- [ ] Max 3 commits per session enforced
- [ ] autoskill/SKILL.md always requires approval
- [ ] Cooldown between commits (optional)

**Estimate:** 2 pts, Low

---

## Execution Order

```
PHASE 1 (Foundation):
  STORY-127-001 (8 pts) -- GitOperations class design

PHASE 2 (Parallel):
  STORY-127-002 (5 pts) -- Family propagation detection
  STORY-127-003 (3 pts) -- Confidence threshold evaluation

PHASE 3 (Integration):
  STORY-127-004 (3 pts) -- Remote sync workflow (depends on 001)
  STORY-127-005 (2 pts) -- Circuit breaker (depends on 001)
```

---

## Quality Gates

| Gate | Criteria | Threshold |
|------|----------|-----------|
| Lint | `ruff check backend/engines/git_operations.py` | 0 errors |
| Type | `mypy backend/engines/git_operations.py` | 0 errors |
| Tests | `pytest tests/test_git_operations.py` | All pass |
| Coverage | Lines covered | > 80% |

---

## New File Inventory

| File | Story | Purpose |
|------|-------|---------|
| `backend/engines/git_operations.py` | 001 | Core GitOperations class |
| `tests/test_git_operations.py` | 001 | Unit tests |

---

## Modified File Inventory

| File | Change |
|------|--------|
| `backend/engines/__init__.py` | Export GitOperations |
| `.claude/skills/autoskill/SKILL.md` | Reference GitOperations integration |

---

## Technical Notes

### Brier Score vs. Confidence Clarification

The user request specified "Brier Score > 0.8" but this would indicate a **poor** prediction (Brier ranges 0.0=perfect to 1.0=worst). The design interprets this as **Confidence > 0.80**, which:

- Translates to Brier = 0.04 if prediction is correct (Excellent)
- Translates to Brier = 0.64 if prediction is wrong (Critical)

The system tracks actual Brier scores post-hoc for calibration feedback via the ERC (Epistemics Research Council) agent.

### Git Operations Delegation

Per CLAUDE.md: "All Git/GitHub operations MUST go through the `/github` skill (or `github-mgr` agent)."

The `GitOperations` class does NOT implement git commands directly. It:
1. Prepares commit metadata (files, message, confidence)
2. Invokes `/github` skill for actual git operations
3. Verifies outcomes and emits events

---

## Points Summary

| Story | Points | Complexity |
|-------|--------|------------|
| STORY-127-001 | 8 | Medium-High |
| STORY-127-002 | 5 | Medium |
| STORY-127-003 | 3 | Low-Medium |
| STORY-127-004 | 3 | Low-Medium |
| STORY-127-005 | 2 | Low |
| **Total** | **21** | |

---

## Verification Checklist

- [ ] `python -c "from backend.engines.git_operations import GitOperations"` succeeds
- [ ] `pytest tests/test_git_operations.py -v` all pass
- [ ] `ruff check backend/engines/git_operations.py` 0 errors
- [ ] `mypy backend/engines/git_operations.py` 0 errors
- [ ] Family registry parser handles all 15 families
- [ ] Circuit breaker blocks after 3 commits
- [ ] autoskill/SKILL.md edits require manual approval
