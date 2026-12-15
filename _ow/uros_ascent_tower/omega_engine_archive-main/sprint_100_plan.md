# Sprint 100 Plan

**Date:** 2026-02-01
**Theme:** Leadership Council Loop & 1:1 Agent/Skill Synchronization
**Total Points:** 21
**Branch:** sprint-100

---

## Sprint Goal

Create the leadership council loop and family structure using newly defined agents and skills for SADC and Curious Council. Achieve 1:1 synchronization between Claude Code and Agents MCP SDLC artifacts. Archive unneeded components (no deletions).

---

## Stories

### [STORY-100-001] Review and Organize procurator-sadc Family

**As a** system architect
**I want** the procurator-sadc family skills to have documented constraints and family membership
**So that** the SADC leadership council has consistent, propagatable skill behaviors

#### Acceptance Criteria

- [ ] All 6 skills have "Related Skills" section referencing family members
- [ ] All 6 skills reference family_registry.md
- [ ] Shared constraints documented in each skill's Constraints section
- [ ] family_registry.md updated with procurator-sadc family definition

#### Skills in Scope

1. `procurator-sadc`
2. `architecture-governance`
3. `delivery-health-audit`
4. `ppandt-calibration`
5. `exec-questions`
6. `decision-log-and-followthrough`

#### Test Requirements

- [ ] Test type: Manual verification
- [ ] Test file: N/A (documentation sprint)
- [ ] Coverage target: 100% skills reviewed
- [ ] Assertion quality criteria:
  - [ ] Each skill file contains "Related Skills" section
  - [ ] Each skill file contains "family_registry.md" reference

#### Technical Notes

- Review existing skill structure
- Add missing sections without changing functionality
- Update family_registry.md with new family

#### Estimate

- Points: 3
- Complexity: Medium

---

### [STORY-100-002] Create Cartographer Skill (World-Model/Observability)

**As a** meta-system operator
**I want** a Cartographer skill that maintains a living map of the agent/skill ecosystem
**So that** we can detect symmetry breaks and make the hyperdimensional system visible

#### Acceptance Criteria

- [ ] Cartographer skill created at `.claude/skills/cartographer/skill.md`
- [ ] Event Spine specification included (JSONL format)
- [ ] Symmetry-break detector patterns documented
- [ ] Integration points with autoskill, symmetry-hunter, improve-autoskill, review-skills
- [ ] Added to meta family in family_registry.md
- [ ] Skill loads without error

#### Test Requirements

- [ ] Test type: Manual verification
- [ ] Test file: N/A (new skill creation)
- [ ] Coverage target: Skill loads successfully
- [ ] Assertion quality criteria:
  - [ ] Skill file has valid YAML frontmatter
  - [ ] All required sections present

#### Technical Notes

- Base content from `.anomalon/sprints/100/0_planning_documents/cartographer.md`
- Include Event Spine schema from `closed_skills_mgmt_improvement_system.md`
- Define weekly cadence for reports

#### Estimate

- Points: 5
- Complexity: High

---

### [STORY-100-003] Review and Organize procurator-cc Family

**As a** system architect
**I want** the procurator-cc (Curious Council) family skills to have documented constraints and family membership
**So that** the Curious Council leadership has consistent, propagatable skill behaviors

#### Acceptance Criteria

- [ ] All 7 skills have "Related Skills" section referencing family members
- [ ] All 7 skills reference family_registry.md
- [ ] Shared constraints documented in each skill's Constraints section
- [ ] family_registry.md updated with procurator-cc family definition

#### Skills in Scope

1. `procurator-cc`
2. `cc-chair`
3. `anti-bullshit-audit`
4. `consequence-design`
5. `triad-inquiry`
6. `cross-council-symmetry`
7. `blackrod-followthrough`

#### Test Requirements

- [ ] Test type: Manual verification
- [ ] Test file: N/A (documentation sprint)
- [ ] Coverage target: 100% skills reviewed
- [ ] Assertion quality criteria:
  - [ ] Each skill file contains "Related Skills" section
  - [ ] Each skill file contains "family_registry.md" reference

#### Technical Notes

- Review existing skill structure
- Add missing sections without changing functionality
- Update family_registry.md with new family

#### Estimate

- Points: 3
- Complexity: Medium

---

### [STORY-100-004] Sync Claude Code Agents to SDLC

**As a** system maintainer
**I want** all Claude Code agents to be mirrored in SDLC agents folder
**So that** we have 1:1 mapping and can use Agents MCP for orchestration

#### Acceptance Criteria

- [ ] All 29 Claude Code agents exist in `.anomalon/agents/`
- [ ] Each agent has its own folder with matching `.md` file
- [ ] No orphaned agents in SDLC (archive if not in Claude Code)

#### Claude Code Agents to Sync

```
aiml, autoskill, blackrod, build-validator, career, code-review, commit,
database, database-sme, debug, developers, devops, documentation, fastapi,
linter, master-github-manager, normalization-auditor, pedagogy, postgresql,
procurator-sadc, product-owner, react, refactor, releases, scrum,
security-scanner, sprint-architect, student, test-runner
```

#### Test Requirements

- [ ] Test type: File comparison
- [ ] Test file: Bash verification script
- [ ] Coverage target: 100% agents synced
- [ ] Assertion quality criteria:
  - [ ] Count matches (29 = 29)
  - [ ] Names match

#### Technical Notes

- Copy from `.claude/agents/` to `.anomalon/agents/`
- Create folder structure: `{agent-name}/{agent-name}.md`
- Archive any SDLC agents not in Claude Code

#### Estimate

- Points: 3
- Complexity: Low

---

### [STORY-100-005] Sync Claude Code Skills to SDLC

**As a** system maintainer
**I want** all Claude Code skills to be mirrored in SDLC skills folder
**So that** we have 1:1 mapping and consistent skill definitions

#### Acceptance Criteria

- [ ] All 69 Claude Code skills exist in `.anomalon/skills/`
- [ ] Each skill has its own folder with `skill.md` file
- [ ] Folder structure matches (including subfolders like `_shared/`)
- [ ] No orphaned skills in SDLC (archive if not in Claude Code)

#### Test Requirements

- [ ] Test type: File comparison
- [ ] Test file: Bash verification script
- [ ] Coverage target: 100% skills synced
- [ ] Assertion quality criteria:
  - [ ] Count matches (69 = 69)
  - [ ] Folder names match

#### Technical Notes

- Copy from `.claude/skills/` to `.anomalon/skills/`
- Preserve folder structure exactly
- Archive any SDLC skills not in Claude Code

#### Estimate

- Points: 5
- Complexity: Medium

---

### [STORY-100-006] Archive Old Schemas and Duplicates

**As a** system maintainer
**I want** obsolete schemas and duplicates archived (not deleted)
**So that** the codebase is clean while preserving history

#### Acceptance Criteria

- [ ] `.anomalon/agents/schemas/` moved to `.anomalon/agents/_archived/schemas/`
- [ ] `.anomalon/skills/_archived/duplicate-variants/` removed (already archived)
- [ ] Archive README updated with reason for archive
- [ ] No files deleted (only moved)
- [ ] Git history preserved

#### Test Requirements

- [ ] Test type: File verification
- [ ] Test file: Bash verification script
- [ ] Coverage target: 100% items archived
- [ ] Assertion quality criteria:
  - [ ] Original paths empty or non-existent
  - [ ] Archive paths contain moved files
  - [ ] `git status` shows moves not deletes

#### Technical Notes

- Use `git mv` for moves to preserve history
- Create archive README explaining what was archived and why
- Verify with `git status` that changes are tracked as renames

#### Estimate

- Points: 2
- Complexity: Low

---

## Sprint Summary

| Story | Points | Priority | Status |
|-------|--------|----------|--------|
| STORY-100-001 | 3 | P1 | TODO |
| STORY-100-002 | 5 | P1 | TODO |
| STORY-100-003 | 3 | P1 | TODO |
| STORY-100-004 | 3 | P2 | TODO |
| STORY-100-005 | 5 | P2 | TODO |
| STORY-100-006 | 2 | P3 | TODO |
| **Total** | **21** | | |

---

## Dependencies

```
STORY-100-001 ─┐
               ├─> STORY-100-004 (sync agents)
STORY-100-003 ─┘

STORY-100-002 ──> STORY-100-005 (sync skills, includes Cartographer)

STORY-100-004 ─┐
               ├─> STORY-100-006 (archive after sync)
STORY-100-005 ─┘
```

---

## Risks

| Risk | Mitigation |
|------|------------|
| Large number of files to sync | Use batch copy commands |
| Accidental deletion | Archive only, verify with git status |
| Family registry conflicts | Review existing families first |

---

*Sprint 100 Plan - 2026-02-01*
