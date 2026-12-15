# Sprint 103: Planning

## Objective

Consolidate orchestration infrastructure into single database.

## Scope

- Create `orchestration` database
- Migrate engines from `pipelines` DB
- Drop legacy `logos` and `pipelines` DBs
- Update backend settings
- Create alembic config

## Out of Scope

- Sub-engine registry (Sprint 104)
- Skill manifests (Sprint 104)
- Agent governance (Sprint 104)

## Risks

| Risk | Mitigation |
|------|------------|
| Data loss during migration | Migrate before drop |
| Broken references | Update settings.py |

## Dependencies

None
