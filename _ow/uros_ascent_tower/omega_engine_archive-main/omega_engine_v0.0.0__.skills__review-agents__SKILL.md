---
name: review-agents
description: Reviews and audits Claude Code agents for relevance, quality, and usefulness to the Anomalon project. Use when cleaning up agents, identifying unused agents, or assessing agent quality. Triggers on "review agents", "audit agents", "clean up agents".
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

# Agents Review Algorithm

Systematically audit `.claude/agents/` to identify useful vs. unused agents for the Anomalon project.

## Agent Design Principles

- **No bloat**: Agents should NOT duplicate functionality of other agents
- **Project-specific only**: Include agents that serve the SDLC workflow and Anomalon-specific needs
- **Consolidate related agents**: Prefer one comprehensive agent over many fragmented ones
- **Archive, don't delete**: Move unused agents to `_archived/` for reference

## Model Tier Assignment Policy

When reviewing or creating agents, assign model tiers based on reasoning complexity:

| Tier | Use For | Examples |
|------|---------|---------|
| **opus** | Complex reasoning, research, domain expertise, adversarial analysis, strategic synthesis, multi-step planning | physics-prof, math-prof, thanatos, panepistimion, sentinel, pedagogy, blackrod, orchestrator, database_dev, are |
| **sonnet** | Structured/formulaic work, pattern matching, code review, process execution, build fixing | code-review, debug, autoskill, build-error-resolver, e2e-runner, dianoia, erc, student |
| **haiku** | Administrative tasks, fast validation, lightweight orchestration | build-validator, secretary_cc, secretary_sadc, secretary_uc |

**Default bias:** When uncertain, lean toward the higher tier. Opus 4.6 adaptive thinking manages cost automatically by scaling reasoning effort to task complexity.

## Step 1: Categorize Agents by Relevance

### Core Agents (KEEP - High Value)
Agents directly used in sprint execution and daily development:
- `blackrod` - Enforcement agent, sprint oversight
- `developers-dev` - Consolidated developer (levels: architect/senior/developer/apprentice)
- `database-dev` - Database development and optimization
- `devops-dev` - CI/CD and infrastructure
- `qa-dev` - Quality assurance and testing
- `security-dev` - Security engineering
- `aiml-dev` - AI/ML development
- `scrum` - Sprint facilitation

### Sprint Workflow Agents (KEEP - Operational)
Agents used in sprint workflow:
- `sprint-architect` - Sprint planning and technical design
- `product-owner` - Backlog and requirements
- `reviewer` - Code review agent
- `build-validator` - Fast haiku build validation
- `test-runner` - Fast haiku test execution
- `linter` - Fast haiku linting
- `security-scanner` - Fast haiku security scans

### Council/Hierarchy Agents (EVALUATE)
Part of the organizational hierarchy:
- `*-council` agents - Council coordination
- `procurator-*` agents - Council leadership
- `anomalon` - Root agent

### Faculty/Academic Agents (LIKELY UNUSED)
Academic specialty agents not relevant to SDLC:
- `math-*`, `mathematics-faculty` - Mathematics specialties
- `phil-*`, `philosophy-faculty` - Philosophy specialties
- `hist-*`, `history-faculty` - History specialties
- `anthro-*`, `anthropology-faculty` - Anthropology specialties
- `neuro-*`, `neuroscience-faculty` - Neuroscience specialties
- `psych-*`, `psychology-faculty` - Psychology specialties
- `socio-*`, `sociology-faculty` - Sociology specialties
- `cs-*`, `cs-faculty` - Computer Science theory (not practical dev)
- `ir-*`, `ir-faculty` - International Relations specialties
- `rel-*`, `religious-studies-faculty` - Religious Studies specialties
- `epist-*`, `epistemics-faculty` - Epistemics specialties
- `mind-*`, `mind-faculty` - Mind/Cognition specialties
- `phys-*`, `physics-faculty` - Physics specialties
- `rhet-*`, `rhetoric-faculty` - Rhetoric specialties
- `stem-*`, `stem-faculty` - STEM specialties
- `*-router` - Router agents for faculties

## Step 2: Audit Each Agent

For each agent, check:

```markdown
### Agent: {agent-name}

**Location**: `.claude/agents/{agent-name}.md`

**Relevance Score** (1-5):
- 5 = Used weekly in sprints
- 4 = Used monthly
- 3 = Occasionally useful
- 2 = Rarely applicable
- 1 = Never used / not applicable

**Quality Check**:
- [ ] Has valid YAML frontmatter (name, description, tools, model)
- [ ] Description matches actual functionality
- [ ] Tools list is appropriate for the agent's purpose
- [ ] Model selection follows three-tier policy (opus for complex reasoning/research/domain expertise, sonnet for structured/formulaic work, haiku for admin/fast-validation)
- [ ] Instructions are clear and actionable
- [ ] No outdated patterns or references
- [ ] Not duplicating another agent's functionality

**Recommendation**: KEEP / IMPROVE / CONSOLIDATE / ARCHIVE
```

## Step 3: Generate Report

Create an agents audit report:

```markdown
# Agents Audit Report - {date}

## Summary
- Total agents: {count}
- Keep (core): {count}
- Keep (sprint): {count}
- Evaluate: {count}
- Archive candidates: {count}

## Actions Required

### High Priority
- [ ] {action 1}
- [ ] {action 2}

### Archive These Agents
- {agent-1}: {reason}
- {agent-2}: {reason}

### Improve These Agents
- {agent-1}: {what to fix}
```

## Step 4: Execute Cleanup

After review approval:

1. **Archive unused agents**:
   ```bash
   mkdir -p .claude/agents/_archived
   mv .claude/agents/{agent-name}.md .claude/agents/_archived/
   ```

2. **Update database** (if agent is in agents.agents table):
   ```sql
   -- Mark as archived (soft delete) or remove
   DELETE FROM agents.agents WHERE agent_name = '{agent-name}';
   ```

3. **Document decisions** in sprint retrospective

## Quick Commands

```bash
# Count total agents
ls .claude/agents/*.md | wc -l

# List all agent names
ls .claude/agents/*.md | xargs -n1 basename | sed 's/.md$//' | sort

# Find agents without proper frontmatter
for f in .claude/agents/*.md; do
  head -1 "$f" | grep -q '^---' || echo "Missing frontmatter: $f"
done

# Check agent file sizes (larger = more detailed)
wc -l .claude/agents/*.md | sort -n

# Count agents by prefix
ls .claude/agents/*.md | xargs -n1 basename | sed 's/.md$//' | cut -d'-' -f1 | sort | uniq -c | sort -rn

# Find duplicate-looking agents (same prefix)
ls .claude/agents/*.md | xargs -n1 basename | sed 's/.md$//' | \
  awk -F'-' '{print $1"-"$2}' | sort | uniq -c | sort -rn | head -20
```

## Faculty Archive Plan

The faculty agents (~240 agents) are academic specialties not used in SDLC. Archive in bulk:

```bash
# Create archive directory
mkdir -p .claude/agents/_archived

# Archive all faculty patterns
for pattern in "math-" "phil-" "hist-" "anthro-" "neuro-" "psych-" "socio-" \
               "cs-" "ir-" "rel-" "epist-" "mind-" "phys-" "rhet-" "stem-" \
               "*-router" "*-faculty"; do
  for f in .claude/agents/${pattern}*.md 2>/dev/null; do
    [ -f "$f" ] && mv "$f" .claude/agents/_archived/
  done
done

# Count archived
ls .claude/agents/_archived/*.md 2>/dev/null | wc -l
```

## Integration with review-skills

Run both reviews together for comprehensive cleanup:

```
/review-agents  # Audit agents
/review-skills  # Audit skills
```

Ensure agent-skill alignment:
- Each SDLC agent should have corresponding skills assigned
- Archived agents should not have active skill assignments

## Related Skills

| Skill | Relationship |
|-------|--------------|
| review-skills | Parallel skill for skill cleanup |
| autoskill | Session learning and skill updates |
| symmetry-hunter | Pattern detection across agents/skills |

**Family:** meta (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED, EVIDENCE_BASED

Summary:
- All archive/delete decisions require explicit approval (APPROVAL_REQUIRED)
- Recommendations must cite specific evidence (relevance score, usage data) (EVIDENCE_BASED)
