---
name: review-skills
description: Reviews and audits skills in .claude/skills/ and .anomalon/skills/ (one or both) for relevance, quality, and usefulness. Use when cleaning up skills, identifying unused skills, or assessing skill quality. Triggers on "review skills", "audit skills", "clean up skills".
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: meta-tooling
  uros_mapping: UROS-9
  families: [meta, procurator-lc]
  status: Goo
  invariance_level: Tier 9
  codex_ref: tiers/t09_meta_orchestrator
```

# Skills Review Algorithm

Systematically audit **both** skill roots when present:
- **`.claude/skills/`** — Claude Code skills (local, slash-command / agent loading).
- **`.anomalon/skills/`** — MCP / source-of-truth skills (directory-based skill packages; may be synced or canonical).

If only one root exists, audit that one. If both exist, audit both and report per root plus combined actions.

## Skill Design Principles

- **No bloat**: Skills should NOT duplicate knowledge Claude Code already has
- **Project-specific only**: Include conventions, paths, and patterns unique to this codebase
- **Consolidate related skills**: Prefer one comprehensive skill over many fragmented ones (e.g., 9 postgres skills → 1)
- **Delete, not archive**: User maintains 400+ agents/skills in MCP server - delete unused from Claude Code

## Target Count

- **`.claude/skills/`:** Target ~30 skills maximum (keep Claude Code lean). Source of truth for bulk content: MCP server; add from MCP as needed. Same for agents: ~30 max in `.claude/agents/`.
- **`.anomalon/skills/`:** No fixed target; audit for relevance, YAML, and consolidation. Contains directory-based skills plus lambda-engine (and `lambda-references/` as reference docs, not skills).

## Step 1: Categorize Skills by Relevance

**Scope:** For each root that exists (`.claude/skills/`, `.anomalon/skills/`), list directory-based skills: directories that contain `SKILL.md` or `skill.md`, excluding `_shared`, `_templates`, `_archived`. In `.anomalon/skills/`, treat `lambda-engine/lambda-references/` as reference docs, not skill packages. Then categorize as below.

### Core Skills (KEEP - High Value)
Skills directly used in daily development:
- `commit` - Git commits
- `code-review` - PR reviews
- `debug` - Bug investigation
- `lint` - Code linting (Python, JS, Markdown consolidated)
- `run-tests` - Test execution
- `github` - GitHub and Git operations (consolidated)
- `handoff` - Agent handoffs

### Project-Specific Skills (KEEP - Anomalon)
Skills tailored to this codebase:
- `access-sdlc-database` - SDLC database queries
- `alembic-migration` - Database migrations
- `fastapi` - FastAPI endpoints and templates (consolidated)
- `postgresql` - All PostgreSQL patterns (consolidated from 9 skills)
- `react` - React development (consolidated)
- `ci-cd` - CI/CD pipelines (consolidated)
- `python-architect` - Clean Architecture + DDD + EDD (consolidated)
- `async-patterns` - Async Python
- `redesign-golden-agent` - GAT template updates
- `blackrod` - Enforcement agent skill
- `sprint-*` - Sprint management skills
- `incident-management` - Incident response and postmortems
- `vulnerability-management` - Security vulnerability handling

### Potentially Useful (EVALUATE)
Skills that might be useful but need review:
- `architecture-decision-records` - ADR documentation
- `api-design-principles` - API patterns
- `secure-*` / `security-*` - Security skills
- `ci-*` / `github-actions-templates` - CI/CD
- `docker-service-containers` - Docker patterns
- `logging-config` - Logging setup
- `index-selection-advisor` - DB optimization
- `tech-debt-tracker` - Debt tracking

### Likely Unused (CANDIDATES FOR REMOVAL)
Skills not relevant to Anomalon:
- Graphics/GPU: `gpu-*`, `graphics-*`, `mesh-processing-*`, `geometry-*`
- Robotics: `kinematics-solver`, `dynamics-and-control`, `motion-planning-*`, `ros-*`, `hardware-*`
- Compiler/PL: `lexer-*`, `grammar-*`, `ir-*`, `codegen-*`, `type-*-engine`, `lambda-calculus-*`, `dsl-design-*`
- Math-heavy: `calculus-*`, `eigenvalue-*`, `matrix-*`, `linear-algebra-*`, `numerical-*`
- Unrelated: `react-native-*`, `grant-proposal-*`, `viz-storytelling`

## Step 2: Audit Each Skill

For each skill (in each root that exists), check:

**Family compliance (optional):** When reviewing multiple skills or a family, run `/symmetry-hunter --families-only` to verify all family members have required sections (Constraints, Related Skills). See [family_registry.md](../_shared/family_registry.md).

```markdown
### Skill: {skill-name}

**Root**: .claude | .anomalon
**Location**: `.claude/skills/{skill-name}/SKILL.md` or `.anomalon/skills/{skill-name}/SKILL.md` (or `skill.md`)

**Relevance Score** (1-5):
- 5 = Used weekly
- 4 = Used monthly
- 3 = Occasionally useful
- 2 = Rarely applicable
- 1 = Never used / not applicable

**Quality Check**:
- [ ] Has valid YAML frontmatter (name, description)
- [ ] Description matches actual functionality
- [ ] Instructions are clear and actionable
- [ ] No outdated patterns or references
- [ ] Templates (if any) work correctly
- [ ] Not duplicating Claude Code's built-in knowledge
- [ ] No consolidation candidates (related skills that should merge)

**Recommendation**: KEEP / IMPROVE / CONSOLIDATE / ARCHIVE
```

## Step 3: Generate Report

Create a skills audit report. When both roots exist, include a summary per root and combined actions:

```markdown
# Skills Audit Report - {date}

## Summary

### .claude/skills/ (if present)
- Total skills: {count}
- Keep (core): {count}
- Keep (project): {count}
- Evaluate: {count}
- Archive/Delete candidates: {count}

### .anomalon/skills/ (if present)
- Total directory-based skills: {count} (exclude _shared, _templates, _archived; lambda-references are refs, not skills)
- Same categories as above as applicable.

## Actions Required

### High Priority
- [ ] {action 1}
- [ ] {action 2}

### Archive These Skills
- {skill-1}: {reason}
- {skill-2}: {reason}

### Improve These Skills
- {skill-1}: {what to fix}
```

## Step 4: Execute Cleanup

After review approval:

1. **Delete unused skills** (per root):
   ```bash
   rm -rf .claude/skills/{skill-name}   # when removing from Claude Code
   rm -rf .anomalon/skills/{skill-name} # when removing from .anomalon (rare; prefer deprecate)
   ```

2. **Delete unused agents**:
   ```bash
   rm .claude/agents/{agent-name}.md
   ```

3. **Document decisions** in sprint retrospective

## Claude Code Hooks Gotcha

When writing PreToolUse/PostToolUse hooks:
- Returning `{decision: "allow", reason: "..."}` displays the reason as ERROR in UI
- Only include `reason` when you want a visible reminder (e.g., BLOB protocol reminders)
- For silent allow: `{decision: "allow"}` only - no reason field
- Always handle empty stdin gracefully: check `!input || input.trim() === ""`

## Quick Commands

Run for each root that exists (use .claude and/or .anomalon).

```bash
# Count directory-based skills (exclude _shared, _templates, _archived)
for root in .claude/skills .anomalon/skills; do
  [ -d "$root" ] || continue
  count=$(find "$root" -maxdepth 1 -type d ! -name '_*' -exec test -f {}/SKILL.md -o -f {}/skill.md \; -print 2>/dev/null | wc -l)
  echo "$root: $count"
done

# List skill names per root
for root in .claude/skills .anomalon/skills; do
  [ -d "$root" ] || continue
  echo "=== $root ==="
  for d in "$root"/*/; do
    [ -f "${d}SKILL.md" ] || [ -f "${d}skill.md" ] && basename "$d"
  done | sort
done

# Find skills without SKILL.md/skill.md (directory present but no main file)
for root in .claude/skills .anomalon/skills; do
  [ -d "$root" ] || continue
  for d in "$root"/*/; do
    [ -f "${d}SKILL.md" ] || [ -f "${d}skill.md" ] || echo "$d"
  done
done

# Skill file sizes (either root)
find .claude/skills .anomalon/skills -maxdepth 2 \( -name SKILL.md -o -name skill.md \) -exec wc -l {} \; 2>/dev/null | sort -n
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| autoskill | Session learning and skill updates |
| improve-autoskill | Skill effectiveness optimization |
| symmetry-hunter | Pattern detection and standardization |
| review-agents | Parallel skill for agent cleanup |
| skill-compressor | Executes compression strategies (delete, consolidate, extract, split) |
| skill-compression-analysis | Produces analysis report with compression candidates |

**Family:** meta (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED, EVIDENCE_BASED

Summary:
- All deletion decisions require explicit approval (APPROVAL_REQUIRED)
- Recommendations must cite specific evidence (relevance score, usage data) (EVIDENCE_BASED)
