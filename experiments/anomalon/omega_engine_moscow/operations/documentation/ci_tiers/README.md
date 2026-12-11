# CI/CD: production first, then four infrastructure tiers

AuthorityEffect: None. These are design notes, not an approved plan and not a purchase. Prices are rough estimates for orientation, not quotes; check the vendor calculators before spending anything.

## Read this first

[Production Minimum](00_production_minimum.md) is the plan until the first anomalon.com release: four lanes, five release criteria, no new spending. It is independent of the tiers below.

The four tiers are **infrastructure CI**: how the same lanes could run on bigger machines. They are references, not a roadmap. A tier is adopted when a measured constraint requires it (queue time, timeouts, minutes spent, a workload that does not fit), not when revenue or income reaches some level.

| # | Document | Rough cost | Status |
|---|---|---|---|
| 4 | [Poor man: now](04_poor_man_now.md) | $0 | adopt, with Production Minimum |
| 3 | [Jeremy's got a job](03_jeremy_has_a_job.md) | ~$50–300/mo | defer until measurements justify it |
| 2 | [Enterprise](02_enterprise_10m.md) | ~$150k–300k/yr incl. people | planning reference |
| 1 | [Rich man: the 1996 supercomputer](01_rich_man_supercomputer.md) | $10M+ capex | research-computing vision, outside the production roadmap |

## Research lanes

Production has its own lanes (P0–P3, in the Production Minimum). Research CI uses these. The times are **targets**, not today's figures.

| Lane | What it runs | Target | Today |
|---|---|---|---|
| L0 fast | `pr_fast_gate.py --base origin/main` on changed files | < 2 min | slower: `pr-fast.yml` installs Rust and runs a release-mode language census on every PR |
| L1 PR | impacted crates (`impacted_crates.py`), selected pytest | < 15 min | partly in `pr-fast.yml`; the web suite is a production lane (P1) and has no GitHub job yet |
| L2 main | every Rust crate, every Python suite, core Lean, evidence gate, language census | < 60 min | run on request in the cloud container |
| L3 nightly | native integration (Postgres + wal2json, Redis, Redis Cluster, Docker), Windows parity, full Lean, mutation | hours | `symbol-game-pr.yml` on a nightly schedule; the rest by hand |
| L4 perf | benchmarks on one fixed hardware SKU, recorded as evidence, never pass/fail | fixed | not run |
| L5 research | MUB6 search, finite cochain campaigns, Woland bouts | budgeted per run | on the author's go |

## Principles every tier keeps

1. **Correctness tests never assert wall-clock.** Deadlines are on progress, not seconds. The smplcache catch-up failure (a 30-second window a 4-core runner could not meet) is the reference case. Speed is an L4 measurement.
2. **No floats on the evidence path.** Certifiers compare; they do not recalculate. Float work (model inference, numerical search) yields proposals only, inside a sealed f64 contract the author holds.
3. **Model output carries AuthorityEffect None.** Merges, releases and status upgrades stay with the author.
4. **A receipt is custody, not behavior.** It names command, tool version, exit status, scope, commit SHA and host class, and a receipt from an older head is not one for the new head. It shows a run happened; whether the application works is checked separately (Production Minimum, criterion 4).
5. **Toolchains should be pinned; today they are not uniformly.** Python is 3.12 in most workflows but 3.14 in `release-verification.yml`; Rust 1.97.0 is pinned only in the pr-fast evidence step; the Node runtime is unpinned (the lockfile pins packages, not Node). Aligning them is open work, and no tier change upgrades a toolchain silently.
6. **Paid model calls are opt-in.** No lane spends on an LLM API without the author's go.
7. **Untrusted code never reaches a persistent runner.** Self-hosted runners are ephemeral (one job, then destroyed), hold no long-lived secrets, and run only trusted branches, never fork PRs.

## The estate being tested (main, 2026-11-11)

Per the fast gate's language census: about 819k live lines of Rust (1.07M tracked) and 442k live lines of Python (1.09M tracked), plus 58k lines of Lean and the Next.js app in `anomalon_web`. Integration tests need Postgres 16 with wal2json, Redis, a six-node Redis Cluster and a Docker daemon. Windows parity runs in `release-verification.yml`.
