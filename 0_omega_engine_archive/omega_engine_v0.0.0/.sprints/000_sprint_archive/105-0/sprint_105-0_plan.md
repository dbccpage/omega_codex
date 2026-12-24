# Sprint 105-0: Tech Debt Cleanup

**Source:** Sprint 104 & 105 Retrospectives
**Date:** 2026-02-04
**Status:** PLANNING
**Type:** Cleanup Sprint

---

## Sprint Goal

> Pay down technical debt and complete action items from Sprints 104 and 105 before proceeding with new feature work.

---

## Consolidated Debt & Action Items

### From Sprint 104 Retrospective

| ID | Priority | Item | Owner | Source |
|----|----------|------|-------|--------|
| AI-104-01 | P1 | Add `script.py.mako` check to migration CI | devops_dev | Action Item |
| AI-104-02 | P1 | Add manifest loading integration test | qa_dev | Action Item |
| AI-104-03 | P2 | Move utility scripts to `scripts/` directory | developers_dev | Action Item |
| AI-104-04 | P2 | Document `orchestration` as canonical engine DB | database_dev | Action Item |
| AI-104-05 | P2 | Generate manifests for remaining skills | sadc-lead | Action Item |
| EP-104-01 | P2 | Evaluate UUID vs SERIAL for new tables | database_dev | Improvement |

### From Sprint 105 Retrospective

| ID | Priority | Item | Owner | Source |
|----|----------|------|-------|--------|
| DEBT-105-001 | P2 | Sentinel schema has no FK to agents.agents | database_dev | Tech Debt |
| DEBT-105-002 | P1 | No Sentinel MCP tools created yet | sadc-lead | Tech Debt |
| DEBT-105-003 | P2 | Phylax/Akrites agents not seeded | def-lead | Tech Debt |
| DEBT-105-004 | P1 | No automated alert triggers | devops_dev | Tech Debt |
| AI-105-01 | P1 | Create Sentinel MCP tools | sadc-lead | Action Item |
| AI-105-02 | P1 | Implement alert triggers | devops_dev | Action Item |
| AI-105-03 | P2 | Seed Phylax and Akrites agents | def-lead | Action Item |
| AI-105-04 | P2 | Add FK constraints to sentinel schema | database_dev | Action Item |
| AI-105-05 | P3 | Create Sentinel dashboard | qa_dev | Action Item |

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-105-0-001: Sentinel MCP tools | 5 | P1 | sadc-lead | DEBT-105-002, AI-105-01 |
| STORY-105-0-002: Alert trigger infrastructure | 5 | P1 | devops_dev | DEBT-105-004, AI-105-02 |
| STORY-105-0-003: Migration CI validation | 3 | P1 | devops_dev | AI-104-01 |
| STORY-105-0-004: Manifest loading tests | 3 | P1 | qa_dev | AI-104-02 |
| STORY-105-0-005: Phylax & Akrites agents | 3 | P2 | def-lead | DEBT-105-003, AI-105-03 |
| STORY-105-0-006: Sentinel FK constraints | 2 | P2 | database_dev | DEBT-105-001, AI-105-04 |
| STORY-105-0-007: Scripts directory cleanup | 1 | P2 | developers_dev | AI-104-03 |
| STORY-105-0-008: Orchestration DB docs | 2 | P2 | database_dev | AI-104-04 |

**Total Points:** 24

---

## Stories

### STORY-105-0-001: Sentinel MCP Tools

**As a** system operator
**I want** MCP tools for Sentinel operations
**So that** I can query observations, raise alerts, and request enforcement

#### Acceptance Criteria

- [ ] `sentinel_list_observations` tool — query observations by type, subject, time range
- [ ] `sentinel_raise_alert` tool — programmatically raise alert
- [ ] `sentinel_get_alerts` tool — query alerts, filter by resolved/unresolved
- [ ] `sentinel_request_enforcement` tool — request enforcement action (requires auth)
- [ ] `sentinel_get_calibration` tool — query agent calibration stats

#### Technical Notes

Add to `mcp_servers/agents_mcp/`:

- `handlers/sentinel.py` — handler implementations
- Update `tool_definitions.py` — add tool schemas
- Update `server.py` — register handlers

#### Estimate

- Points: 5
- Complexity: Medium

---

### STORY-105-0-002: Alert Trigger Infrastructure

**As a** sentinel operator
**I want** automated alert triggers
**So that** alerts are raised when conditions are met

#### Acceptance Criteria

- [ ] AGENT_ORPHAN trigger: BLOB-1 without BLOB-2 after 2x expected_duration
- [ ] CALIBRATION_POOR trigger: rolling Brier > 0.40
- [ ] Trigger infrastructure (polling or event-driven)
- [ ] Document trigger configuration

#### Technical Notes

Options:

1. **Polling:** Scheduled job queries sentinel.blobs for orphans
2. **Event-driven:** Hook into MCP BLOB submission
3. **Hybrid:** Event for immediate, polling for catch-up

Start with polling (simpler), migrate to event-driven later.

#### Estimate

- Points: 5
- Complexity: Medium

---

### STORY-105-0-003: Migration CI Validation

**As a** developer
**I want** CI to validate Alembic setup
**So that** missing templates are caught before merge

#### Acceptance Criteria

- [ ] Check `script.py.mako` exists for each alembic_* directory
- [ ] Validate migration chain (no broken down_revision)
- [ ] Add to GitHub Actions workflow
- [ ] Document in CLAUDE.md

#### Technical Notes

Add script: `scripts/validate_alembic.py`

```python
# Check for template
# Check alembic history --verbose succeeds
# Check head is reachable from base
```

#### Estimate

- Points: 3
- Complexity: Low

---

### STORY-105-0-004: Manifest Loading Tests

**As a** QA engineer
**I want** integration tests for skill manifests
**So that** manifest schema errors are caught in CI

#### Acceptance Criteria

- [ ] pytest fixture loads all manifests from `.anomalon/skills/manifests/`
- [ ] Validate each against MANIFEST_SCHEMA.md
- [ ] Test required fields present
- [ ] Test enum values valid
- [ ] Add to pytest suite

#### Technical Notes

Location: `tests/test_manifests.py`

Use existing `validate_manifests.py` logic in pytest.

#### Estimate

- Points: 3
- Complexity: Low

---

### STORY-105-0-005: Phylax & Akrites Agents

**As a** security operations lead
**I want** Phylax (NOC) and Akrites (JSOC) agents seeded
**So that** L4 security teams have agent definitions

#### Acceptance Criteria

- [ ] Create `.anomalon/agents/phylax.md` (24/7 NOC)
- [ ] Create `.anomalon/agents/akrites.md` (Special Ops)
- [ ] Insert to `sdlc.agents.agents` with council_abbrev
- [ ] Create skill manifests for both
- [ ] Document escalation paths

#### Technical Notes

Both report to Blackrod (L3). Phylax handles WARNING/ALERT, Akrites handles CRITICAL.

#### Estimate

- Points: 3
- Complexity: Low

---

### STORY-105-0-006: Sentinel FK Constraints

**As a** database administrator
**I want** FK constraints from sentinel to agents schema
**So that** referential integrity is maintained

#### Acceptance Criteria

- [ ] Add FK from sentinel.blobs.agent_name to agents.agents.agent_name
- [ ] Add FK from sentinel.alerts.subject_id to agents.agents.agent_id (where applicable)
- [ ] Handle NULL cases gracefully
- [ ] Create migration 068_sentinel_fk_constraints.py

#### Technical Notes

May need to add index on agents.agents.agent_name first.
Consider: Should agent_name be UNIQUE? Currently not enforced.

#### Estimate

- Points: 2
- Complexity: Low

---

### STORY-105-0-007: Scripts Directory Cleanup

**As a** developer
**I want** utility scripts in `scripts/` directory
**So that** root directory stays clean

#### Acceptance Criteria

- [ ] Create `scripts/` directory
- [ ] Move any root-level utility scripts
- [ ] Update any references
- [ ] Add `scripts/README.md`

#### Technical Notes

Root should only have: config files, CLAUDE.md, LICENSE, pyproject.toml, etc.

#### Estimate

- Points: 1
- Complexity: Trivial

---

### STORY-105-0-008: Orchestration DB Documentation

**As a** new developer
**I want** clear documentation on which database is canonical for engines
**So that** I don't accidentally use the wrong database

#### Acceptance Criteria

- [ ] Update CLAUDE.md to clarify: `orchestration` DB for engines/pipelines
- [ ] Note that `pipelines` DB was merged
- [ ] Document in `.anomalon/DATABASE.md`
- [ ] Add connection examples

#### Technical Notes

This prevents the "pipelines database does not exist" error we hit in Sprint 104.

#### Estimate

- Points: 2
- Complexity: Low

---

## Quality Gates

| Gate | Threshold | Status |
|------|-----------|--------|
| Sentinel MCP tools | 5 tools | Pending |
| Alert trigger exists | 1 trigger | Pending |
| Migration CI check | In workflow | Pending |
| Manifest tests | In pytest | Pending |
| Zero P1 debt remaining | 0 | Pending |

---

## Out of Scope

- Full Sentinel dashboard (defer to 106)
- Complete alert trigger coverage (just ORPHAN + CALIBRATION)
- Ares and Aspis agent definitions (already exist from 104)
- Remaining skill manifests beyond top 10

---

## Dependencies

| Dependency | Status | Risk |
|------------|--------|------|
| Sentinel schema (Sprint 105) | ✅ Complete | None |
| Blackrod agent (Sprint 105) | ✅ Complete | None |
| MCP server infrastructure | ✅ Exists | None |
| CI/CD pipeline | ✅ Exists | None |

---

## Risk Assessment

| Risk | Impact | Likelihood | Mitigation |
|------|--------|------------|------------|
| MCP tool integration issues | Medium | Low | Follow existing tool patterns |
| Alert trigger false positives | Medium | Medium | Start with conservative thresholds |
| FK constraint migration fails | Low | Low | Test in dev first |

---

*Debt paid. Foundation strengthened. Ready for Sprint 106.*

---

## Approval

| Role | Status |
|------|--------|
| Scrum Master | Pending |
| Blackrod | Pending |
| SADC Lead | Pending |
