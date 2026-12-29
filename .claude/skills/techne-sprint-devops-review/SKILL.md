---
name: techne-sprint-devops-review
description: "Pre-retro CI and deploy gate: pr_fast_gate, local_ci, clippy, Vercel, Render, Supabase, CircleCI receipts."

operad_source_colours: ["State"]
operad_target_colour: "State"
operad_arity: 1
operad_residual: "unknown"
---

# `techne-sprint-devops-review`

**AuthorityEffect:** `None`. Verifies CI, build, security, and platform deploy receipts before retrospective or production promotion.
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`
**Shared Laws:** [sprint_gates.md](../_shared/sprint_gates.md#cicd-and-production-deploy-gates).

## 1. Repo & Local CI Gate Chain

Run only applicable lanes based on changed files; record every output path in `devops_review.md`:

1. **Fast PR Gate:**
   ```bash
   python -m omega_engine_operations.use_cases.cicd.pr_fast_gate --base origin/main
   ```
   Covers syntax, ruff, line endings, targeted Python tests, `rule-gate`, `op-inventory`, `skill-listing`, `f64-contract`, `language-census`, `provider-channel`, `py-float-contract`, and `web`.
2. **Local CI & Cryptographic Receipt (core crates / release-bound):**
   ```bash
   python -m omega_engine_operations.entrypoints.local_ci
   ```
   Verify with `python -m omega_engine_operations.entrypoints.local_ci_receipt_verifier verify ...` when external verification is required.
3. **Rust Format & Clippy (`-j 1` OOM guard, when Rust touched):**
   ```bash
   cargo fmt --manifest-path omega_engine/crates_rs/Cargo.toml --all --check
   cargo clippy -j 1 --manifest-path omega_engine/crates_rs/Cargo.toml -p <crate> --all-targets -- -D warnings
   ```
4. **Host Parity & Operad (when skills/rules/workflows touched):**
   ```bash
   python omega_engine_operads/skills/governance-host-parity/scripts/check_host_parity.py
   python omega_engine_operads/skill_operad/validate_operad.py
   python omega_engine_operads/skill_operad/skill_compiler/rule_gate.py
   ```

## 2. Platform Deploy & Receipt Matrix

Every row in `devops_review.md` must record `PASS` + receipt or `N/A -- <reason>`:

| Platform | Verification & Receipt Standard |
| --- | --- |
| **Vercel** (`anomalon_web`) | Run `pr_fast_gate --base origin/main --web-only` (add `--release-candidate` for Playwright E2E on P3). Confirm `web_dependencies.json` is current (`vercel-ignore-build.mjs`), server secrets are not in `NEXT_PUBLIC_*`, and log preview URL + deploy ID + rollback ID. |
| **Render** (`anomalon-pfp-engine`) | Verify `omega_engine_pfp/infrastructure/deployment/render.yaml` and `omega_symbol_game serve` (`--locked` release build, `sync: false` secrets). Confirm `/healthz` returns `200` on deployed SHA, `PFP_SPONSOR_*` / `PFP_WORK_*` spend caps match policy, and log rollback SHA. |
| **Supabase** (when DB/RLS touched) | Run migration up + down cleanly on local DB, confirm `ENABLE ROW LEVEL SECURITY` on every new table + authorized/unauthorized negative-control query PASS, verify zero `SUPABASE_SERVICE_ROLE_KEY` in client bundles, check generated TS types, and record PITR/backup checkpoint before `db push`. |
| **CircleCI + Docker** (`.circleci/config.yml`, `docker/`) | Confirm CircleCI `anomalon-ci-cd` passes `governance-and-anti-slop`, `web-product-gate`, `engine-rust-gate`, and (on `main`/`release/*`) `docker-build-and-smoke`, and archive `release_packet_summary.json` / `docker_smoke_receipt.json` before `human-prod-approval`. |

## 3. Human Promotion Fence & Exit Gate

1. Enforce `human-promotion-firewall`: agents emit `SPRINT_DEVOPS_REVIEW: PASS` and preview/verification receipts only; production promotion (`release-verification.yml` / prod deploy) requires explicit human action.
2. Emit `omega_engine_ppo/plans/sprints/{NNN}/devops_review.md` and run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage devops \
     --receipt-out omega_engine_ppo/plans/sprints/{NNN}/evidence/devops_gate_receipt.json
   ```
3. If `PASS`, proceed to `/techne-sprint-retrospective {NNN}`. If `BLOCKED`, log blockers in `1_issues/`.
