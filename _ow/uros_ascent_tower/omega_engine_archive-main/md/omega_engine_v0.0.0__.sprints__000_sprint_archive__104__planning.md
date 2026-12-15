# Sprint 104: Planning

## Objective

Establish machine-readable contracts for engines, skills, and agents. Formalize council governance.

## Scope

| Category | Items |
|----------|-------|
| Engine Registry | sub_engines table, Thanatos L4 teams |
| Council Governance | Meetings structure, council_meeting_engine |
| Skill Manifests | YAML schema, 10 conversions |
| Agent Governance | 50 agents → councils |
| Cleanup | misc_docs consolidation |

## Out of Scope

- Lesson content (067)
- Calibration (105)
- Jupyter agent (future)

## Risks

| Risk | Probability | Impact | Mitigation |
|------|-------------|--------|------------|
| Scope creep | Medium | High | Hard limits |
| Schema complexity | Low | Medium | Minimal schema |
| Agent assignment time | Medium | Medium | Batch assign |

## Dependencies

- Sprint 103: ✓ Complete (orchestration DB)
- Blocks: Sprint 105

## Timeline

| Day | Focus |
|-----|-------|
| 1 | Engine registry + sub_engines |
| 2 | Thanatos L4 teams |
| 3 | Council meetings structure |
| 4 | Skill manifests (5) |
| 5 | Skill manifests (5) + agent assignment |
| 6 | misc_docs cleanup |
| 7 | Review + retrospective |
