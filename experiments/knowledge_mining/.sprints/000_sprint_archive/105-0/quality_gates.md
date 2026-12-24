# Sprint 105-0 Quality Gates

**Sprint:** 105-0 - Tech Debt Cleanup
**Date:** 2026-02-04

---

## Quality Gates

| Gate | Description | Threshold | Validation |
|------|-------------|-----------|------------|
| **G1** | Sentinel MCP tools | 5 tools in tool_definitions.py | Count tools prefixed `sentinel_` |
| **G2** | Alert trigger | At least 1 functional | Test AGENT_ORPHAN trigger |
| **G3** | Migration CI | Check in workflow | Verify GitHub Actions step |
| **G4** | Manifest tests | In pytest suite | Run `pytest tests/test_manifests.py` |
| **G5** | P1 debt zero | No P1 items remaining | Review debt tracker |

---

## Validation Commands

### G1: Sentinel MCP Tools

```bash
grep -c "sentinel_" mcp_servers/agents_mcp/tool_definitions.py
# Expected: >= 5
```

### G2: Alert Trigger

```bash
# Query for orphan detection script/job
ls scripts/*orphan* || ls backend/*orphan*
```

### G3: Migration CI

```bash
grep -l "validate_alembic" .github/workflows/*.yml
# Expected: At least one match
```

### G4: Manifest Tests

```bash
pytest tests/test_manifests.py -v
# Expected: All pass
```

### G5: P1 Debt

```bash
# Manual review of sprint_105-0_plan.md
# All P1 items should have ✅ status
```

---

## Exit Criteria

- [ ] All 5 gates PASS
- [ ] Zero P1 items remaining
- [ ] All P2 items either DONE or documented as deferred

---

*Quality is not negotiable. Debt is paid in full.*
