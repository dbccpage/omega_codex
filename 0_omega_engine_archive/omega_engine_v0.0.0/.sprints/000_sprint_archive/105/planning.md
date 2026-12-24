# Sprint 105: Planning

## Objective

Define and implement the Sentinel Program — Blackrod and the distributed verification layer.

## Scope

| Category | Items |
|----------|-------|
| Sentinel Architecture | Position above orchestration, schema |
| Blackrod Agent | Definition, skills, manifest |
| BLOB Tracking | BLOB-1 spawn, BLOB-2 despawn, Brier scores |
| Execution Monitoring | Sprint logs, pipeline tracking, engine logs |
| Alert Protocol | Alert types, escalation, enforcement |

## Out of Scope

- NOC (Phylax) full implementation
- Akrites (JSOC) full implementation
- Calibration dashboards
- Real-time UI

## Risks

| Risk | Probability | Impact | Mitigation |
|------|-------------|--------|------------|
| Over-engineering | High | High | Minimal viable sentinel |
| Performance | Medium | High | Async, non-blocking |
| Scope creep | High | Medium | Observation focus |

## Dependencies

- Sprint 104: Contracts & Registry (prerequisite)
- Blocks: Sprint 106 (Dashboards)

## Timeline

| Day | Focus |
|-----|-------|
| 1 | Sentinel architecture design |
| 2 | Database schema (sentinel, blob tables) |
| 3 | Blackrod agent + manifest |
| 4 | BLOB-1/BLOB-2 implementation |
| 5 | Execution log schema |
| 6 | Alert types + escalation |
| 7 | Enforcement actions + testing |
| 8 | Review + retrospective |
