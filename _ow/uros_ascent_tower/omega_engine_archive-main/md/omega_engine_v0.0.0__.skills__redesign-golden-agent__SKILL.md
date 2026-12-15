---
name: redesign-golden-agent
description: Redesign or update the Golden Agent Template (GAT). Use when creating new agent templates, updating the BLOB protocol, or refactoring agent identity structure.
aliases:
  - gat
  - golden-agent
  - agent-template
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: meta-tooling
  uros_mapping: UROS-9
  families: [meta]
  status: Goo
  invariance_level: Tier 9
  codex_ref: tiers/t09_meta_orchestrator
```

# Redesign Golden Agent Template (GAT)

Skill for redesigning, updating, or refactoring the Golden Agent Template - the canonical template from which all agents in the LOGOS hierarchy derive their structure.

## Trigger Conditions

Use this skill when:
- Redesigning the agent template structure
- Updating BLOB protocol versions (v5.x → v6.x)
- Adding new sections to agent prompts
- Refactoring the metrics/evaluation structure
- Standardizing agent identity patterns

## Golden Agent Template Location

**Canonical Path:**
```
.anomalon/agents/schemas/agent_golden_template/agent_v7.md
```

This is the **single source of truth** for agent prompt structure. All SADC agents, council agents, and university agents should derive their structure from this template.

**Injection Modules Path:**
```
.anomalon/agents/schemas/injections/
├── blob_protocol.md          # BLOB protocol (fallback, prefer database)
├── operational_behaviors.md  # Standard behaviors
└── hierarchy_template.md     # Hierarchy template
```

**Database Template Source:**
```sql
SELECT * FROM agents.evaluation_metrics_templates
WHERE eval_metrics_template_name LIKE 'Agent Self-Evaluation%'
ORDER BY eval_metrics_template_version DESC;
```

## Current Template Structure (v7.0)

### Design Philosophy

GAT v7.0 is **minimal and injectable**:
- Template is ~90 lines (down from ~500 lines in v6.1)
- Shared content is injected at spawn time
- BLOB protocol comes from database, not filesystem
- Standard behaviors and hierarchy are modular

### Injection Placeholders

| Placeholder | Source | Description |
|-------------|--------|-------------|
| `<!-- INJECT:BLOB_PROTOCOL -->` | Database | BLOB schema from `agents.evaluation_metrics_templates` |
| `<!-- INJECT:OPERATIONAL_BEHAVIORS -->` | Filesystem | Standard behaviors |
| `<!-- INJECT:HIERARCHY -->` | Filesystem | Hierarchy template |
| `<!-- INJECT:SKILLS -->` | Database | Agent skills from `agents.skill_assignments` |

### Sections

| Section | Purpose |
|---------|---------|
| YAML Frontmatter | Name, description, version metadata |
| Identity | Agent code, level, specialty, reports-to |
| Dynamic Identity | Level-based role table |
| Hierarchy Position | Injected organizational placement |
| Prime Directives | Core priorities (5 max) |
| Core Responsibilities | Role scope table |
| Scope Boundaries | What agent does/doesn't do |
| Skills | Injected from database |
| BLOB Protocol | Injected from database |
| Operational Behaviors | Injected standard behaviors |

### Key Protocol Elements

1. **BLOB Protocol (v6.2, database-injected)**
   - BLOB1 (spawn): `mcp__agents__submit_evaluation_start()` before work
   - BLOB2 (despawn): `mcp__agents__submit_evaluation_end()` after work
   - Two-Row Invariant: Every agent run writes exactly 2 rows
   - Templates fetched from `agents.evaluation_metrics_templates` at spawn

2. **HFD Basis Vectors**
   - Hunger: Completion pressure [0,1]
   - Fear: Uncertainty/risk [0,1]
   - Desire: null (until embodied)

3. **Hilbert Basis Outcomes**
   - success, partial, blocked, failure

## Redesign Workflow

### Step 1: Analyze Current Template

```
Read the GAT at: .anomalon/agents/schemas/agent_golden_template/agent_v7.md
```

Understand:
- Current section structure
- BLOB protocol version
- Metrics schema
- Identity patterns

### Step 2: Identify Changes

Document proposed changes:
- New sections to add
- Sections to remove
- Protocol updates
- Schema changes

### Step 3: Draft New Template

Create or update sections following the existing pattern:
- Use markdown tables for structured data
- Include JSON examples for schemas
- Document validation rules
- Keep version changelog updated

### Step 4: Validate Changes

Ensure:
- [ ] BLOB protocol backward compatible or versioned
- [ ] All placeholder variables documented
- [ ] MCP invocation examples updated
- [ ] Metrics schema matches database columns
- [ ] Hierarchy examples accurate

### Step 5: Update Downstream Agents

After template changes, propagate to:
- `.anomalon/agents/` - All council agents
- `.claude/agents/` - Claude Code agent definitions

## Version History

| Version | Date | Changes |
|---------|------|---------|
| v7.0 | 2026-01 | Minimal injectable template, database-based BLOB injection |
| v6.2 | 2026-01 | Per-target Brier scores, duration estimates |
| v6.1 | 2026-01 | spawn/despawn naming, lifetime_events, telemetry |
| v5.4 | 2025-12 | start_client_request_id, HFD basis, Frankfurt checks |
| v5.3 | 2025-11 | Two-Row Invariant, Brier scoring |

## Related Files

- `.anomalon/agents/schemas/agent_golden_template/agent_v7.md` - GAT v7.0 template
- `.anomalon/agents/schemas/injections/` - Injection module files
- `mcp_servers/agents_mcp/template_injection.py` - Database injection system
- `mcp_servers/agents_mcp/handlers/agent_handlers.py` - Agent prompt handler
- `mcp_servers/agents_mcp/handlers/evaluation_handlers.py` - BLOB handlers
- `alembic_sdlc/versions/020_evaluation_metrics_templates.py` - Template table
- `alembic_sdlc/versions/031_seed_v53_evaluation_templates.py` - Template seeding

## Example: Adding a New Section

To add a new section (e.g., "Security Protocols"):

1. Read the current template
2. Identify appropriate placement (after Scope Boundaries)
3. Draft section with:
   - Clear heading (## Security Protocols)
   - Table of protocols
   - Examples if applicable
4. Update version changelog
5. Test that MCP prompt injection still works

## Example: Updating BLOB Protocol

To update BLOB version (e.g., v6.1 → v6.2):

1. Document changes in version changelog
2. Update metrics JSON structure
3. Update validation checklist
4. Create new schema files: `run_start.v6.2.json`, `run_end.v6.2.json`
5. Create Alembic migration for new columns
6. Update evaluation_handlers.py

## Related Skills

| Skill | Relationship |
|-------|--------------|
| autoskill | Captures patterns that inform agent design |
| review-skills | Reviews skill structure for agent alignment |
| symmetry-hunter | Finds patterns across agents and skills |
| blackrod | Enforces agent compliance with GAT |

**Family:** meta (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED, NO_DELETE

- **Never break backward compatibility** without version bump
- **Always update version changelog** when making changes
- **Keep template under 600 lines** for readability
- **Test MCP injection** after structural changes
- **Propagate changes** to downstream agents within same sprint
