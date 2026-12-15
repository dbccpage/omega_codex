# Sprint 315-0: Cleanup Sprint

**Source:** Sprint 315 Retrospective Action Items
**Date:** 2026-03-21
**Type:** Cleanup sprint (tech debt)
**Branch:** feat/tower-audit-repairs

## Sprint Goal

Address action items from Sprint 315 retrospective: add automated routing table completeness verification and capture executable descoping evidence.

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-315-0-001 | 2 | P2 | integration_architect | Retro Action #1: Automated routing table completeness check |
| STORY-315-0-002 | 1 | P3 | domain_architect | Retro Action #2: Run and capture descoping grep evidence |

**Total:** 3 points

## Story Details

### [STORY-315-0-001] Automated routing table completeness check

**As a** domain oracle operator
**I want** a script that verifies every Lambda domain maps to a skill routing entry
**So that** routing gaps are caught before Phase 0i runtime

#### Acceptance Criteria
- [ ] Script reads Lambda `domain_span` values from codex (`omega_core/src/ascent/.codex/lambdas.yaml`)
- [ ] Script reads routing table domain patterns from `tower-omniversal-scholar/SKILL.md`
- [ ] Script reads available skill files from `.claude/skills/`
- [ ] Script reports unrouted domains (domains in codex with no routing entry)
- [ ] Script reports orphaned routing entries (routes to nonexistent skills)
- [ ] Script outputs a coverage summary (routed/total domains)

#### Test Requirements
- [ ] Test type: Script validation (not unit test — this is a verification script)
- [ ] Test file: Run the script and verify output contains expected sections
- [ ] Coverage target: N/A (verification script, not library code)
- [ ] **Assertion quality criteria:**
  - [ ] Script exits 0 when all domains are routed
  - [ ] Script exits non-zero when unrouted domains exist
  - [ ] Output format is parseable (structured, not free text)

#### Technical Notes
- Data sources:
  - `lambdas.yaml` has `domain_span: [list]` field per Lambda entry (221 documented Lambdas)
  - `tower-omniversal-scholar/SKILL.md` has routing table in markdown table format
  - `.claude/skills/*/SKILL.md` are the target skill files
- Implementation: Python script (can use PyYAML for YAML parsing, regex for markdown table extraction)
- Location: `scripts/verify_routing_completeness.py` (new)
- Not all domain_span values will map 1:1 to routing keywords. The script should use fuzzy matching or a mapping table for known equivalences (e.g., `oncological_topology` -> `ONCO-TOPO`)

#### Estimate
- Points: 2
- Complexity: Medium (YAML parsing + markdown table extraction + domain matching)

---

### [STORY-315-0-002] Capture descoping grep evidence

**As a** sprint planner
**I want** actual grep output captured in `descoping_decisions.md`
**So that** evidence is verifiable, not just documented commands

#### Acceptance Criteria
- [ ] Run each grep command from `descoping_decisions.md` against the codebase
- [ ] Capture actual output (including "0 results" confirmation)
- [ ] Update `.sprints/315/descoping_decisions.md` with grep output under each item
- [ ] Each descoped item shows: command run, result count, sample output (if any)

#### Test Requirements
- [ ] Test type: Manual verification (documentation update, not code)
- [ ] Test file: N/A
- [ ] Coverage target: N/A
- [ ] **Assertion quality criteria:**
  - [ ] Each grep command is actually executed (not copy-pasted from plan)
  - [ ] Results match the documented "0 results" claim for geology/geography
  - [ ] Any non-zero results are explained

#### Technical Notes
- 3 descoped items to verify: geology, geography, cosmology-standalone
- Grep targets: `lambdas.yaml`, `omega_core/src/ascent/algebra/lambdas/`, `omega_core/src/`
- Cosmology verification: confirm `/physics --domain cosmo` covers the content

#### Estimate
- Points: 1
- Complexity: Low (run commands, paste output)

## Pre-Sprint Discovery

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| STORY-315-0-001 | `ls scripts/verify_routing*` | NOT FOUND | Implement as planned |
| STORY-315-0-002 | `grep -ri "geolog" lambdas.yaml` | 0 results confirmed | Capture output in doc |

## Sprint Type Classification

- **Type:** Cleanup (tech debt from Sprint 315 retrospective)
- **Executable code:** 1 new script (STORY-315-0-001)
- **Documentation updates:** 1 file (STORY-315-0-002)
- **Tests:** Script validation only (no unit test suite)
