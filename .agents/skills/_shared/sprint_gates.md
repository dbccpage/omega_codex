---
kind: law
authority_effect: None
status: live
owner: techne-council
---
# Shared Sprint Gates

Single source of truth for sprint lifecycle gates. Referenced by `techne-sprint-manager`, `techne-sprint-planning`, `techne-sprint-planning-review`, `techne-sprint-execution`, `techne-sprint-devops-review`, `techne-sprint-retrospective`, `techne-sprint-vp-briefing`, and `techne-sprint-svp-briefing`.

## Hard Gates

1. **Executable Gate Law:** Prose never certifies a stage. Every transition runs `python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage <stage>`.
2. **Pre-Gate (Already Committed):** Before opening a sprint phase, run `git log --oneline --grep="sprint-{NNN}"`. If the sprint already landed on `main`, generate missing closure docs from the commit and stop; never re-execute.
3. **Full Workflow for Cleanup Sprints (`N-0`):** Cleanup sprints follow the same 6-stage path as primary sprints (`techne-sprint-planning` -> `techne-sprint-planning-review` -> `techne-sprint-execution` -> `techne-sprint-devops-review` -> `techne-sprint-retrospective` -> `techne-sprint-vp-briefing`).
4. **Worktree & Branch Isolation:** Execution requires a dedicated sprint branch (`git rev-parse --abbrev-ref HEAD` matching `sprint-{NNN}`, never `main` or `master`). Stage explicit paths only; never run `git add -A` or `git add .` while other agents may share the checkout.
5. **No Path = No Credit:** Every `DONE_WITH_RECEIPT` story in `completion.md` must link a non-empty file under `omega_engine_ppo/plans/sprints/{NNN}/evidence/`. Text-only claims ("it works") receive zero credit.
6. **Blackrod Blocking Gate & Mitigation Law:** If `omega_engine_ppo/plans/sprints/{NNN}/1_issues/blackrod_action_report.md` declares a blocking `## Enforcement Decision` (`BLOCK_APPROVAL`, `FORCE_FIXES`, `STRIP_DONE_CREDIT`, `QUARANTINE`, `ROLLBACK`, or `ESCALATE_TO_SVP`), `sprint_gate_verifier --stage devops` (and later stages) refuses progression with `BLACKROD_ENFORCEMENT_BLOCK`. Unblocking requires either (a) remediating the defect, saving a non-empty artifact under `evidence/`, recording the prior hold under `## Prior Enforcement History`, and setting `## Enforcement Decision` to `NO_ACTION` with `## Resolution Evidence`, or (b) recording `ARCHITECT_OVERRIDE` with explicit `## Architect Override Rationale`.

## Required Sprint Documents

Canonical root: `omega_engine_ppo/plans/sprints/{NNN}/` (template: `000_sprint_template/`).

| Stage | Required Artifacts |
| --- | --- |
| Planning | `0_planning_documents/discovery.md`, `1_issues/`, `evidence/`, `kickoff.md`, `quality_gates.md`, `sprint_{NNN}_plan.md` |
| Planning Review | `review.md` (`Status: APPROVED` with PO + `techne-code-soviet-inspector` + Blackrod sign-off) |
| Execution | `completion.md` + per-story artifacts under `evidence/` |
| DevOps Review | `devops_review.md` (`SPRINT_DEVOPS_REVIEW: PASS` + CI/deploy receipts) |
| Retrospective | `retrospective.md` (metrics, Soviet Inspector summary, stopping-rule disposition, meta-learning hash) |
| VP Briefing / Archive | `vp_briefing.md` (with `Risk Score`); if `Risk Score > 0.7`, also `1_issues/vp_escalation_to_svp.yaml` and `1_issues/svp_briefing.md` |

> **No-code / design-spike exception:** If `0_planning_documents/` stays empty because deliverables live elsewhere, declare `0_PLANNING_DOCUMENTS_EMPTY_OK` in `quality_gates.md`.

## Pre-Sprint Discovery Gate

Before `/techne-sprint-planning-review`, populate `0_planning_documents/discovery.md` from `pre_sprint_checklist.md` with pasted evidence (no `TBD` or empty cells):

1. **Real Baseline Before First Edit:** Paste `git status --short` (classify every uncommitted entry as disposable or sprint-dependency), `pr_fast_gate --base origin/main --plan`, and language baseline (`cargo check -j 1` / `ruff check` / `npm test`).
2. **Per-Story Discovery:** One concrete probe per story showing what already exists.
3. **Content-Claim Sampling:** When an acceptance criterion cites source content, quote the opened `file:line`.
4. **Transformation Correctness Plan:** Merge/port/dedup stories must pre-declare dual-side (source + result) verification, never presence-only counts.

## Anti-Slop and Test Quality Gates

Enforced by `sprint_gate_verifier --diff-base origin/main`, `techne-code-soviet-inspector`, and `techne-software-qa-manager`:

- **Python:** Zero tautological asserts (`assert True`), zero empty tests or bare returns, zero unjustified `pytest.skip`, zero `sys.path.insert` in tests, zero swallowed exceptions (`except Exception: pass`), zero mock-only safety claims.
- **Rust:** Zero `assert!(true)`, zero unreasoned `#[ignore]`, zero naked `.unwrap()` outside test blocks without `// invariant:`. Always pass `-j 1` for Cargo builds/tests.
- **TypeScript / Web:** Zero `@ts-ignore` / `@ts-nocheck` / `as any`, zero `.skip(` tests, zero server secrets (`SUPABASE_SERVICE_ROLE_KEY`, `CLERK_SECRET_KEY`) in client modules.
- **SQL / Supabase:** Every `CREATE TABLE` migration must enable `ROW LEVEL SECURITY` (unless `-- rls-exempt:` is documented) and test both authorized and unauthorized cross-tenant paths.
- **Mutation over Unmeasurable Coverage:** Python `pytest --cov` fails on Python 3.14 with `numpy` (`DECLARED_UNVERIFIED`). Use `techne-mutation-evidence-custody`: inject 1 fault per critical predicate, verify the intended tests turn red, restore cleanly (0 residue).

## CI/CD and Production Deploy Gates

All 4 platforms must be explicitly dispositioned in `quality_gates.md` and `devops_review.md` (`PASS` + receipt or `N/A -- <reason>`):

| Platform | Canonical Commands & Required Receipts |
| --- | --- |
| **GitHub Actions** | `pr_fast_gate --base origin/main` (P0/P1/P2); `release-verification.yml` + `pr_fast_gate --web-only --release-candidate` for P3 release SHAs |
| **CircleCI** | Active `.circleci/config.yml` (`anomalon-ci-cd`): invokes canonical `sprint_gate_verifier`, `pr_fast_gate`, `cargo`, Docker smoke, and emits `release_packet_summary.md` behind `human-prod-approval` |
| **Docker** | Multi-stage `docker/Dockerfile.engine` (`omega_symbol_game serve`), `docker/Dockerfile.web` (`anomalon_web`), `docker/Dockerfile.ci`, and `docker-compose.yml` with `/healthz` checks and non-root runtime users |
| **Vercel** | `anomalon_web` build + `vercel-ignore-build.mjs` / `web_dependencies.json` parity (`pr_fast_gate --web-only`) + preview URL + deploy/rollback ID |
| **Render** | `omega_engine_pfp/infrastructure/deployment/render.yaml` (`--locked` release build) and `omega_symbol_game serve` `/healthz` 200 on commit SHA + spend-cap env check + rollback SHA |
| **Supabase** | Local migration up + down check, `ENABLE ROW LEVEL SECURITY` + negative-control test receipt, generated TS type parity, PITR/backup checkpoint before `db push` |

## Cleanup Sprint Stopping Rule

If a sprint retrospective records **0 remaining code/content defects**, do NOT spawn a follow-up `N-0` sprint; record the termination explicitly in `retrospective.md`. Only spawn `N-0` when concrete defect rows require tracked repair.

## Human Promotion and Risk Escalation

- **Human Promotion Firewall (`human-promotion-firewall`):** Agents emit verified review packets and `COMPLETED_SADC_VP` status only (`AuthorityEffect: None`). Production promotion and `PROMOTED` / `COMPLETED` transitions remain exclusively with the human author.
- **Risk Escalation (`> 0.7`):** `vp_briefing.md` scores sprint risk in `[0.0, 1.0]`. Any score `> 0.7` requires `1_issues/vp_escalation_to_svp.yaml`, `1_issues/svp_briefing.md`, and an entry in `omega_engine_ppo/svp_council_escalation_ledger.yaml` for `L3_logos_techne`.
