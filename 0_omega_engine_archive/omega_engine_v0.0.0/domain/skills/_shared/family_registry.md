--- yaml
title: family_registry
file_name: family_registry.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/family_registry.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Skill Family Registry

Central registry for skill families enabling automated cross-skill propagation.

## Purpose

When autoskill detects a correction in one skill, this registry determines which related skills should receive the same update. This enables:

1. **Consistent corrections** - Fix once, apply everywhere
2. **Reduced manual propagation** - Autoskill proposes family-wide changes
3. **Pattern enforcement** - Shared constraints stay synchronized

## Families

### sprint-workflow

Skills that manage sprint lifecycle ceremonies.

**Members:**

- `sprint-planning`
- `sprint-review`
- `sprint-execution`
- `sprint-devops-review`
- `sprint-retrospective`
- `blackrod`

**Shared Constraints:**

- BLOB submission format (UUID, timestamps)
- Sprint state transitions (planning → review → execution → devops-review → retrospective)
- Quality gate enforcement
- Workflow order violations

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| BLOB format changes | UUID validation | All members |
| State transition rules | "approved" → "executing" | All members |
| Quality gate criteria | Definition of done | sprint-review, sprint-execution |
| Retrospective inputs | Lessons learned format | sprint-retrospective only |

**Related Skills (cross-family):** `github`

---

### code-quality

Skills that enforce code standards and quality checks.

**Members:**

- `lint`
- `code-review`
- `run-tests`
- `ci-cd`
- `frontend-code-review` (.anomalon/skills/ only)
- `security-scan` (.anomalon/skills/ only)
- `test-quality` (.anomalon/skills/ only)
- `refactor` (.anomalon/skills/ only)
- `docker-service-containers` (.anomalon/skills/ only)

**Shared Constraints:**

- Pre-commit checklist items
- CI pipeline integration
- Error message formats
- Severity classifications (CRITICAL/HIGH/MEDIUM/LOW)
- **Test assertion quality standards (no weak assertions)**

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Severity thresholds | "CRITICAL blocks merge" | All members |
| Tool configuration | ruff rules, mypy strict | lint, run-tests |
| Output formats | Error reporting structure | All members |
| Pre-commit hooks | Which checks run when | lint, run-tests, security-scan |

**Related Skills (cross-family):** `github`, `ci-cd`

---

### database

Skills for database design, access, and migrations.

**Members:**

- `postgresql`
- `alembic-migration`
- `database-config`
- `sqlalchemy-orm` (.anomalon/skills/ only)

**Shared Constraints:**

- PostgreSQL 18 ONLY
- Connection string patterns
- Schema naming conventions
- Migration safety rules

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Version constraints | PG 18 only | All members |
| Naming conventions | Table/column naming | All members |
| Migration patterns | Safe ALTER TABLE | alembic-migration |
| ORM patterns | Relationship loading | sqlalchemy-orm |

**Related Skills (cross-family):** `pydantic-models`, `fastapi`

---

### code-generation

Skills that generate or scaffold code.

**Members:**

- `fastapi`
- `api-design-principles`
- `react`
- `pydantic-models`
- `sqlalchemy-orm`
- `async-patterns`
- `python-architect`
- `python-patterns`

**Shared Constraints:**

- Type annotation requirements
- Import ordering
- Docstring format
- Error handling patterns

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Type hints | Required on all functions | All members |
| Import style | Absolute imports preferred | All members |
| Async patterns | TaskGroup usage | fastapi, sqlalchemy-orm |
| Component structure | File organization | react, fastapi |

**Related Skills (cross-family):** `refactor`, `python-architect`

---

### frontend

Skills for frontend development, design systems, and UI/UX.

**Members:**

- `react`
- `frontend-design` (.anomalon/skills/ only)
- `tailwind-design-system` (.anomalon/skills/ only)
- `frontend-code-review` (.anomalon/skills/ only)
- `frontend-testing` (.anomalon/skills/ only)

**Shared Constraints:**

- Accessibility (a11y) compliance required
- Type safety (no `any` types)
- Component isolation (single responsibility)
- Performance-aware (avoid unnecessary re-renders)

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Component patterns | forwardRef, hooks rules | react, frontend-code-review |
| Design tokens | CSS variables, semantic colors | tailwind-design-system, frontend-design |
| Accessibility rules | ARIA, focus management | All members |
| Type patterns | Props interfaces | All members |

**Related Skills (cross-family):** `code-review`

---

### education

Skills for learning, teaching, curriculum development, and content production.

**Members:**

- `student-learning`
- `pedagogy-improvement`
- `education-engine`
- `latex-rendering` (.anomalon/skills/ only)
- `manim` (.anomalon/skills/ only)
- `manim-composer` (.anomalon/skills/ only)
- `presentation-monetizer` (.anomalon/skills/ only)
- `wordpress` (.anomalon/skills/ only)
- `wp-blog-writer` (.anomalon/skills/ only)

**Shared Constraints:**

- EVIDENCE_BASED required
- Learning objectives must be testable
- Retrieval-based verification
- Ring protocol participation

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Retrieval timing | Spaced repetition intervals | All members |
| Probe formats | Diagnostic, transfer, micro-check | All members |
| Ticket schema | STUDENT-TEST format | All members |
| Definition of Done | Hard gates for completion | All members |

**Related Skills (cross-family):** None currently

---

### github

Skills for Git and GitHub operations, including GitHub Actions workflows.

**Primary Agent:** `github-mgr` (`.claude/agents/github-mgr.md`)

**Members:**

- `github` (unified operational skill for all Git/GitHub/Actions operations)

**Note:** `commit` remains in `SKILL_FAMILIES` graph (git_ops.py) for routing
but its functionality is consolidated into `github`. The `commit` skill file
exists in `.claude/skills/commit/` as a lightweight redirect.

**Deleted (consolidated/compressed):**

- `master-github-manager` skill → deleted (functionality in `github`)

**Capabilities:**

- Git operations (commit, push, pull, branch, merge, rebase)
- GitHub operations (PR, issues, releases)
- GitHub Actions (workflow runs, triggers, artifacts, logs)
- Worktree management (parallel sprint isolation)
- Conflict resolution and error recovery

**Shared Constraints:**

- NO_FORCE_PUSH (never force push to main/master)
- DESCRIPTIVE_COMMITS (meaningful commit messages)
- NO_AMEND_PUSHED (never amend pushed commits)
- BRANCH_ISOLATION (each instance on unique branch)

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Branch naming | `sprint-{NNN}` convention | github skill |
| Commit format | HEREDOC with co-author | github skill |
| Protected branch rules | PR workflow for main | github skill |
| GitHub Actions patterns | Workflow commands | github skill |

**Self-Improvement Integration:**

- `/autoskill` → captures corrections to Git/GitHub operations
- `/improve-autoskill` → refines autoskill detection for github patterns
- `/review-skills` → audits github skill for staleness
- `/symmetry-hunter` → finds patterns across Git operations to abstract

**Related Skills (cross-family):** `ci-cd`, `code-review`, `sprint-execution`

---

### testing

Skills for test development, execution, and quality assurance.

**Members:**

- `run-tests`
- `write-unit-tests`
- `systematic-debugging`
- `debug`
- `verification-loop`
- `python-testing-patterns` (.anomalon/skills/ only)
- `frontend-testing` (.anomalon/skills/ only)
- `write-e2e-tests` (.anomalon/skills/ only)
- `e2e-test-loop` (.anomalon/skills/ only)
- `playwright-cli` (.anomalon/skills/ only)
- `run-api-e2e-tests` (.anomalon/skills/ only)
- `tdd-workflow` (.anomalon/skills/ only)

**Shared Constraints:**

- Tests must be deterministic (no flaky tests)
- Coverage targets must be defined
- Test isolation required (no shared state)
- Assertions must be specific (no weak assertions)

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Test structure | Arrange-Act-Assert | All members |
| Mocking patterns | Mock external deps | python-testing-patterns, frontend-testing |
| Coverage thresholds | >= 80% coverage | All members |
| E2E patterns | Page objects, selectors | write-e2e-tests, e2e-test-loop, playwright-cli |

**Related Skills (cross-family):** `code-quality`, `ci-cd`

---

### governance

The proto-cosmic recursive management layer: skills that govern the organization's councils, standards, and strategic direction.

**Hierarchy:**

```
Anomalon
├── procurator-cc (Root Council - inquiry + truth)
│   └── cc-chair, consequence-design, triad-inquiry, anti-bullshit-audit, cross-council-symmetry
├── Blackrod (Enforcement arm)
│   └── blackrod-followthrough, test-quality
├── procurator-uc (Upper Council - strategic synthesis)
│   └── ppandt-calibration, delivery-health-audit, cartographer
└── procurator-lc (Logos Council - governance & standards)
    └── architecture-governance, decision-log-and-followthrough, exec-questions
        └── procurator-sadc (Software Council)
```

**Members:**

- `procurator-cc`
- `procurator-uc`
- `procurator-lc`
- `procurator-sadc`
- `cc-chair`
- `blackrod`
- `architecture-decision-records`
- `epistemic-audit`
- `incident-management`
- `narrative-denoising`
- `vulnerability-management`

**Shared Constraints:**

- EVIDENCE_FIRST: No decisions without evidence
- UNCERTAINTY_EXPLICIT: Ranges and confidence required for key claims
- NO_OWNERSHIP_FOG: Every action has a DRI and due date
- RESPECT_REQUIRED: Challenge claims, not people
- TRADEOFFS_VISIBLE: Explicit acknowledgment of what we're giving up

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Ownership format | DRI + date + success criteria | All members |
| Evidence requirements | "What supports this?" | All members |
| Decision format | ADR-lite with rationale | procurator-lc, procurator-sadc |
| Arbitration format | Positions + tradeoffs + decision | procurator-uc |
| Meeting structure | Agenda + outputs | cc-chair, procurator-sadc |

**Related Skills (cross-family):** `blackrod-followthrough`, `architecture-governance`

---

### procurator-lc

Skills for Logos Council governance: standards, policies, and skill/agent lifecycle.

**Members:**

- `procurator-lc`
- `architecture-governance`
- `decision-log-and-followthrough`
- `exec-questions`
- `review-skills`
- `review-agents`

**Shared Constraints:**

- EVIDENCE_FIRST: No standards without evidence
- STANDARDS_SERVE_NOT_CONSTRAIN: Standards reduce cognitive load, not add bureaucracy
- SUNSET_REQUIRED: Every standard has a review/expiry date
- MIGRATION_BEFORE_DEPRECATION: Deprecation requires migration path

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Standard lifecycle | Proposal → ratification → sunset | procurator-lc, architecture-governance |
| Skill quality gates | Description, triggers, outputs | review-skills, review-agents |
| Anti-handwave questions | "What would falsify this?" | exec-questions |
| Decision tracking | Action + DRI + due + criteria | decision-log-and-followthrough |

**Related Skills (cross-family):** `procurator-cc`, `procurator-sadc`, `blackrod`

---

### procurator-uc

Skills for Upper Council governance: strategic synthesis, priority arbitration, and resource allocation.

**Members:**

- `procurator-uc`
- `ppandt-calibration`
- `delivery-health-audit`
- `cartographer`
- `cross-council-symmetry`

**Shared Constraints:**

- TRADEOFFS_VISIBLE: Arbitration requires explicit tradeoff analysis
- PRIORITIES_EXPLICIT: No implicit priority stacks
- RESOURCES_EVIDENCE_BASED: Allocation tied to outcomes, not politics
- SYMMETRY_SURFACED: Cross-council drift detected and resolved

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Arbitration format | Positions + tradeoffs + decision | procurator-uc |
| Health metrics | R/Y/G posture with uncertainty | delivery-health-audit, ppandt-calibration |
| Symmetry breaks | Drift detection format | cartographer, cross-council-symmetry |
| Strategic bets | Owner + criteria + review date | procurator-uc |

**Related Skills (cross-family):** `procurator-cc`, `procurator-lc`, `blackrod`

---

### procurator-sadc

Skills for SADC (Software Architecture and Development Council) governance and executive oversight.

**Members:**

- `procurator-sadc`
- `architecture-governance`
- `delivery-health-audit`
- `ppandt-calibration`
- `exec-questions`
- `decision-log-and-followthrough`

**Shared Constraints:**

- EVIDENCE_FIRST: No decisions without evidence
- UNCERTAINTY_EXPLICIT: Ranges and confidence required for key claims
- NO_OWNERSHIP_FOG: Every action has a DRI and due date
- RESPECT_REQUIRED: Challenge claims, not people
- FAILURE_ACCEPTED: Blameless; focus on learning and prevention

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Evidence requirements | "What supports this?" | All members |
| Ownership format | DRI + date + success criteria | All members |
| ADR-lite format | Decision log structure | architecture-governance, decision-log-and-followthrough |
| Health metrics | R/Y/G posture format | delivery-health-audit, ppandt-calibration |
| Anti-handwave questions | Failure modes checklist | exec-questions, procurator-sadc |

**Related Skills (cross-family):** `blackrod`, `sprint-review`

---

### procurator-cc

Skills for Curious Council (root council) governance, truth audits, and organizational learning.

**Members:**

- `procurator-cc`
- `cc-chair`
- `anti-bullshit-audit`
- `consequence-design`
- `triad-inquiry`
- `cross-council-symmetry`
- `blackrod-followthrough`

**Shared Constraints:**

- RESPECT_REQUIRED: Challenge claims, not character
- EVIDENCE_FIRST: No decisions without evidence
- UNCERTAINTY_EXPLICIT: Ranges and confidence required for key claims
- HONESTY_REQUIRED: "I don't know" is acceptable; pretending is not
- FAILURE_ACCEPTED: Blameless learning; repeat failures require controls
- NO_STATUS_THEATER: Outcomes or it's noise
- NO_OWNERSHIP_FOG: Every action has DRI + due date
- HUMOR_WITH_CARE: Be funny to reveal truth, never to wound

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Evidence requirements | "What supports this?" | All members |
| Ownership format | DRI + date + success criteria | All members |
| Verification protocols | Blackrod followthrough | blackrod-followthrough, anti-bullshit-audit |
| Meeting structures | Agenda + outputs | cc-chair, procurator-cc |
| Experiment design | Inquiry portfolio | triad-inquiry |
| Council alignment | Drift detection | cross-council-symmetry |
| Consequence levers | Incentive design | consequence-design |

**Related Skills (cross-family):** `blackrod`, `procurator-sadc`, `autoskill`

---

### upper-council-domains

Domain councils that report to Procurator-UC (Upper Council) for strategic synthesis and cross-domain coordination.

**Members:**

- `procurator-ac` (Aletheia - truth/verification)
- `procurator-dc` (Dianoia - media/narrative)
- `procurator-ec` (Ergon - work/career)
- `procurator-gc` (Glossa - language/translation)
- `procurator-kc` (Kybernesis - governance/institutions)
- `procurator-pc` (Panepistimion - education/research)

**Shared Constraints:**

- PEER_REVIEW_REQUIRED: Every significant output reviewed by partner council
- CALIBRATION_TRACKED: ERC provides calibration feedback
- HUMOR_WITH_CARE: Jester-General facet for ego deflation
- EVIDENCE_FIRST: Claims require sources
- UNCERTAINTY_EXPLICIT: Confidence ranges on key assessments

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Peer review format | Ego check + Jester-General | All members |
| Calibration feedback | Brier score integration | All members |
| Output templates | Analysis structure | All members |
| Cross-council links | Coordination tables | All members |
| Anti-patterns | Domain-specific flags | Per-council |

**Peer Review Pairs:**

| Council | Reviews | Is Reviewed By |
|---------|---------|----------------|
| Aletheia | Dianoia | Dianoia |
| Dianoia | Aletheia | Aletheia |
| Ergon | Glossa | Glossa |
| Glossa | Ergon | Ergon |
| Kybernesis | Panepistimion | Panepistimion |
| Panepistimion | Kybernesis | Kybernesis |

**Related Skills (cross-family):** `procurator-uc`, `procurator-erc`, `council-peer-review`

---

### logos-council-domains

Domain councils that report to Procurator-LC (Logos Council) for standards, security, and calibration.

**Members:**

- `procurator-sadc` (Software Architecture and Development Council)
- `procurator-tc` (Thanatos - security/adversarial)
- `procurator-erc` (Epistemics Research Council - calibration)
- `council-peer-review` (orchestration skill)

**Shared Constraints:**

- PEER_REVIEW_REQUIRED: Every significant output reviewed by partner council
- CALIBRATION_TRACKED: ERC provides calibration feedback to all
- HUMOR_WITH_CARE: Jester-General facet for ego deflation
- EVIDENCE_FIRST: Claims require evidence
- ADVERSARIAL_THINKING: Consider attack vectors and failure modes

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Peer review format | Ego check + Jester-General | All members |
| Calibration feedback | Brier score integration | All members |
| Security considerations | Threat model format | procurator-tc |
| Standards governance | Lifecycle format | procurator-lc, procurator-sadc |
| Anti-sycophancy | Truth over comfort | procurator-erc |

**Peer Review Pairs:**

| Council | Reviews | Is Reviewed By |
|---------|---------|----------------|
| SADC | Thanatos | ERC |
| Thanatos | ERC | SADC |
| ERC | SADC | Thanatos |

**Related Skills (cross-family):** `procurator-lc`, `council-peer-review`, `blackrod`

---

### meta

Skills that operate on other skills or the skill system itself.

**Members:**

- `autoskill`
- `improve-autoskill`
- `symmetry-hunter`
- `review-skills`
- `review-agents`
- `redesign-golden-agent`
- `cartographer`
- `agent-native-architecture`
- `commands-reference`
- `iterative-retrieval`
- `learnings-researcher`
- `skill-compressor`
- `skill-loader`
- `strategic-compact`

**Shared Constraints:**

- SELF_REFERENCE required
- APPROVAL_REQUIRED for changes
- Evidence-based proposals
- Metrics tracking

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Self-reference checks | "Does this apply to me?" | All members |
| Approval workflows | User consent before edits | All members |
| Output formats | Report structure | All members |
| Metrics definitions | Capture rate, acceptance rate | autoskill, improve-autoskill |

**Related Skills (cross-family):** `redesign-golden-agent`

---

## Propagation Algorithm

When autoskill detects a correction:

```
1. Identify affected skill(s)
2. Look up family membership in this registry
3. For each family the skill belongs to:
   a. Check if correction matches a propagation pattern
   b. If match, identify target skills
   c. Generate proposals for each target
4. Mark proposals as FAMILY_PROPAGATION type
5. Present all proposals together for review
```

## Family Membership Lookup

```python
FAMILY_REGISTRY = {
    "sprint-workflow": [
        "sprint-planning", "sprint-review",
        "sprint-execution", "sprint-devops-review",
        "sprint-retrospective", "blackrod"
    ],
    "code-quality": [
        "lint", "code-review", "frontend-code-review",
        "run-tests", "security-scan", "test-quality",
        "refactor", "ci-cd", "docker-service-containers"
    ],
    "database": [
        "postgresql", "alembic-migration", "database-config",
        "sqlalchemy-orm"  # .anomalon/skills/ only
    ],
    "code-generation": [
        "fastapi", "api-design-principles", "react",
        "pydantic-models", "sqlalchemy-orm", "async-patterns",
        "python-architect", "python-patterns"
    ],
    "meta": [
        "autoskill", "improve-autoskill",
        "symmetry-hunter", "review-skills",
        "review-agents", "redesign-golden-agent",
        "cartographer", "agent-native-architecture",
        "commands-reference", "iterative-retrieval",
        "learnings-researcher", "skill-compressor",
        "skill-loader", "strategic-compact"
    ],
    "governance": [
        "procurator-cc", "procurator-uc", "procurator-lc",
        "procurator-sadc", "cc-chair", "blackrod",
        "architecture-decision-records", "epistemic-audit",
        "incident-management", "narrative-denoising",
        "vulnerability-management"
    ],
    "procurator-lc": [
        "procurator-lc", "architecture-governance",
        "decision-log-and-followthrough", "exec-questions",
        "review-skills", "review-agents"
    ],
    "procurator-uc": [
        "procurator-uc", "ppandt-calibration",
        "delivery-health-audit", "cartographer",
        "cross-council-symmetry"
    ],
    "procurator-sadc": [
        "procurator-sadc", "architecture-governance",
        "delivery-health-audit", "ppandt-calibration",
        "exec-questions", "decision-log-and-followthrough"
    ],
    "procurator-cc": [
        "procurator-cc", "cc-chair", "anti-bullshit-audit",
        "consequence-design", "triad-inquiry",
        "cross-council-symmetry", "blackrod-followthrough"
    ],
    "upper-council-domains": [
        "procurator-ac", "procurator-dc", "procurator-ec",
        "procurator-gc", "procurator-kc", "procurator-pc"
    ],
    "logos-council-domains": [
        "procurator-sadc", "procurator-tc", "procurator-erc",
        "council-peer-review"
    ],
    "education": [
        "student-learning", "pedagogy-improvement", "education-engine",
        "latex-rendering", "manim", "manim-composer",
        "presentation-monetizer", "wordpress", "wp-blog-writer"
    ],
    "github": [
        "github", "commit"
    ],
    "testing": [
        "run-tests", "python-testing-patterns", "frontend-testing",
        "write-unit-tests", "write-e2e-tests", "e2e-test-loop",
        "playwright-cli", "run-api-e2e-tests", "systematic-debugging",
        "debug", "tdd-workflow", "verification-loop"
    ],
    "frontend": [
        "react", "frontend-design", "tailwind-design-system",
        "frontend-code-review", "frontend-testing"
    ],
}

def get_families(skill_name: str) -> list[str]:
    """Return all families a skill belongs to."""
    return [
        family for family, members in FAMILY_REGISTRY.items()
        if skill_name in members
    ]

def get_family_members(family: str) -> list[str]:
    """Return all members of a family."""
    return FAMILY_REGISTRY.get(family, [])

def get_propagation_targets(skill_name: str) -> list[str]:
    """Return all skills that should receive propagated changes."""
    targets = set()
    for family in get_families(skill_name):
        targets.update(get_family_members(family))
    targets.discard(skill_name)  # Don't include the source skill
    return sorted(targets)
```

## Maintenance

### Adding a New Family

1. Create section with members, constraints, patterns
2. Update `FAMILY_REGISTRY` dict
3. Add cross-family Related Skills links
4. Run `/symmetry-hunter --families-only` to verify

### Adding a Skill to a Family

1. Add skill name to family's Members list
2. Verify skill has family's Shared Constraints
3. Add Related Skills section to skill if missing
4. Update `FAMILY_REGISTRY` dict

### Removing a Skill from a Family

1. Remove from Members list
2. Verify skill doesn't break family propagation
3. Update `FAMILY_REGISTRY` dict
4. Keep Related Skills for manual reference

## Audit

Run during retrospective to verify family integrity:

```bash
# Check all family members exist
/symmetry-hunter --families-only

# Verify propagation patterns work
/autoskill --dry-run --test-propagation
```

---

**Source:** Sprint 058 - Memory System Recursive Learning Plan
**Last Updated:** 2026-02-12 (Sprint 200 — Ghost Pruning)
