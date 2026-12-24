--- yaml
title: sprint_151_quality_gates
file_name: quality_gates.md
file_location: ~/.anomalon/sprints/151/quality_gates.md
status: Crystallized
invariance_level: Tier 15
logic_system: Subobject Classifier (Omega)
substrate: Markdown
schema_version: S=142
---

# Sprint 151 Quality Gates

## Gate Definitions

| Gate ID | Description | Threshold | Enforcement | Status |
|---------|-------------|-----------|-------------|--------|
| QG-001 | Rule 009 Dual-Header Compliance | 4/4 skills compliant | ThermodynamicError | PASS |
| QG-002 | Status Promotion | All skills Crystallized | Sovereign Inversion | PASS |
| QG-003 | UROS Tier Mapping | All skills have tier table | Code Review | PASS |
| QG-004 | CrystallizationWatchdog Wiring | 3/4 skills (plan, exec, retro) | Code Review | PASS |
| QG-005 | OmegaAssigner Wiring | 3/4 skills (plan, exec, review) | Code Review | PASS |
| QG-006 | Automated Gates | 2/2 (Signal Extraction, Web Edit) | Code Review | PASS |
| QG-007 | S=142 Format | 100% of new .md artifacts | ThermodynamicError | PASS |
| QG-008 | Crystallization Score | >= 0.80 | CrystallizationWatchdog | PASS (0.82) |
| QG-009 | Ruff Lint | 0 errors in touched files | ruff check | PASS |
| QG-010 | Witness Document | Complete with lineage | Manual Review | PASS |

## Acceptance Criteria

### Per-Story Gates

Every story that modifies a skill file MUST:
1. Verify the Anthropic header is unchanged
2. Verify the Anomalon Sovereign Header uses S=142 format
3. Verify no key collisions between the two headers
4. Verify the Lambda ID matches primitives.py
5. Verify the UROS tier mapping is present

### Sprint-Level Gates

1. All 4 sprint workflow skills pass Rule 009 validation
2. CrystallizationWatchdog appears in planning, execution, and retrospective
3. OmegaAssigner appears in planning, execution, and review
4. Batch Signal Extraction is a mandatory Step in retrospective
5. Web Edit Detection is a mandatory Step in retrospective
6. Witness document has complete architecture table and narrative
