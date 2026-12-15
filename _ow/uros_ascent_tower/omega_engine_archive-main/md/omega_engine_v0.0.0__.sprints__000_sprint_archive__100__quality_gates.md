# Sprint 100 Quality Gates

**Sprint:** 100
**Theme:** Leadership Council Loop & 1:1 Agent/Skill Synchronization

---

## Gate Definitions

| Gate | Threshold | Measurement |
|------|-----------|-------------|
| Skill syntax | 0 errors | YAML frontmatter validates |
| Skill loading | 100% | All skills load in Claude Code |
| Agent loading | 100% | All agents load via MCP |
| Constraint docs | 100% | All family skills have constraints section |
| Sync verification | 1:1 | Claude Code artifacts match SDLC artifacts |
| Archive integrity | 0 deletions | No files deleted (only moved) |

---

## Story-Level Gates

### STORY-100-001: Review procurator-sadc family

| Check | Status |
|-------|--------|
| All 6 skills have "Related Skills" section | |
| All 6 skills reference family_registry | |
| Shared constraints documented | |

### STORY-100-002: Create Cartographer skill

| Check | Status |
|-------|--------|
| Skill file created at `.claude/skills/cartographer/skill.md` | |
| Event Spine spec included | |
| Skill loads without error | |
| Added to meta family in family_registry | |

### STORY-100-003: Review procurator-cc family

| Check | Status |
|-------|--------|
| All 7 skills have "Related Skills" section | |
| All 7 skills reference family_registry | |
| Shared constraints documented | |

### STORY-100-004: Sync agents to SDLC

| Check | Status |
|-------|--------|
| All 29 Claude Code agents exist in `.anomalon/agents/` | |
| File contents match (or are intentionally different with reason) | |

### STORY-100-005: Sync skills to SDLC

| Check | Status |
|-------|--------|
| All 69 Claude Code skills exist in `.anomalon/skills/` | |
| Folder structure matches | |

### STORY-100-006: Archive old schemas

| Check | Status |
|-------|--------|
| `.anomalon/agents/schemas/` moved to archive (not deleted) | |
| `.anomalon/skills/_archived/duplicate-variants/` removed | |
| Archive README updated | |

---

## Verification Commands

```bash
# Verify skill syntax (YAML frontmatter)
grep -l "^---" .claude/skills/*/skill.md | wc -l

# Count Claude Code agents
ls .claude/agents/*.md | wc -l

# Count Claude Code skills
ls -d .claude/skills/*/ | wc -l

# Count SDLC agents
ls .anomalon/agents/ | wc -l

# Count SDLC skills
ls .anomalon/skills/ | wc -l

# Verify no deletions (git status should show D -> M for moves)
git status --short | grep "^D " | wc -l  # Should be 0 after proper archive
```

---

## Definition of Done

- [ ] All family skills have constraints section
- [ ] Cartographer skill created and documented
- [ ] Claude Code agents == SDLC agents (1:1)
- [ ] Claude Code skills == SDLC skills (1:1)
- [ ] Old schemas archived (verified in `_archived/`)
- [ ] family_registry.md updated with new families
- [ ] Sprint review passed

---

*Sprint 100 Quality Gates - 2026-02-01*
