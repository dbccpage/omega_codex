# Pre-Flight Checklist

`AuthorityEffect: None.` Reference for [`techne-sprint-planning`](../SKILL.md).

## 1. Git & Worktree Hygiene

| Check | Command | Action on Failure |
| --- | --- | --- |
| Current branch | `git rev-parse --abbrev-ref HEAD` | Checkout/create `sprint-{NNN}` before edits |
| Worktree isolation | `git worktree list` | Record active worktrees in `kickoff.md` |
| Uncommitted files | `git status --short` | Classify every entry in `discovery.md` before branching or stashing |

## 2. Orphaned & Repeatedly Deferred Audit

- Check for sprints with `review.md` (`Status: APPROVED`) lacking `retrospective.md`; note briefly if any exist without derailing the active sprint.
- Check recent `retrospective.md` files for items deferred 3+ sprints and resolve priority with `oikonomia-product-manager`.

## 3. Target Environment & Toolchain Checks (Scoped to Sprint Type)

| Target | Quick Check |
| --- | --- |
| **Rust / Render** | `cargo check -j 1 --manifest-path omega_engine/crates_rs/Cargo.toml` (or `omega_engine_pfp/engine_rs/Cargo.toml`) |
| **Python** | `python -m ruff --version && python -m pytest --version` |
| **Web / Vercel** | `cd omega_engine_applications/anomalon_web && npm test && npx tsc --noEmit` |
| **Supabase (if DB touched)** | Verify local Postgres/Supabase CLI readiness and PITR/backup status before migration work |
| **CircleCI (if `.circleci/config.yml` active)** | Confirm config validates and invokes canonical `pr_fast_gate` / `local_ci` commands |
