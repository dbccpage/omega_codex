# Sprint 145 Quality Gates

## Code Quality

- [ ] Ruff lint clean: `python -m ruff check anomalon_kernel/roles/ anomalon_kernel/memory/sprint_logger.py backend/engines/orchestration/`
- [ ] mypy type check clean for changed modules (kernel roles, memory sprint_logger, backend orchestration)
- [ ] No new `print()` in production code (T20); crystallize.py allowed via per-file-ignore
- [ ] Test coverage maintained or improved for touched code

## Security

- [ ] No secrets in code; config via env / .env
- [ ] meta_director and roles do not introduce new external calls without review

## Review

- [ ] Code reviewed and approved (PR sprint-145 → main)
- [ ] ACTIVE_SAGA and 141/saga/README reflect “SAGA closed on merge”
- [ ] Sprint plan and kickoff match committed scope

## Process

- [ ] /sprint-review 145 completed
- [ ] Retrospective completed after merge
- [ ] Orphaned sprints (136, 137) acknowledged or resolved per product owner
