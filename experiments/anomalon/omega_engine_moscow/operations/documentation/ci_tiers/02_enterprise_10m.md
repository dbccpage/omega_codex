# Tier 2: enterprise, a company making $10M a year

AuthorityEffect: None. Design note; prices are rough orientation, not quotes. A planning reference: revenue is a stand-in for "a funded team", not a sizing metric. The real design follows the measured workload and the assurance customers require.

## The idea

A $10M-revenue company does not own a machine room. It rents, pays for reliability and audits, and has one or two people who own the pipeline. Everything lives in one cloud (GCP, per the author's preference) so there is one bill, one identity system and one audit log.

## Shape

| Piece | GCP service | Job |
|---|---|---|
| Runners | GKE with actions-runner-controller, one ephemeral pod or VM per job | clean machine per job; nothing leaks between jobs |
| Capacity | spot node pools for L0–L1, on-demand pools for L2 and releases | PRs cheap; main and releases never preempted |
| Windows | GCE Windows VM pool, scaled to zero when idle | Windows parity on every merge to main |
| Cache | GCS buckets for sccache, Lean `.olean` tarballs, pip wheels, npm | warm builds across ephemeral runners |
| Images | Artifact Registry; runner images baked weekly with pinned toolchains | the same toolchain everywhere |
| Integration services | Postgres 16 + wal2json, Redis, Redis Cluster as throwaway containers per job | tests own their databases; no shared test database |
| GPUs | a small spot pool (L4 class) for nightly L5, scaled to zero | Woland bouts and integer search, budget-capped |
| Signing | Cloud KMS keys; SLSA build provenance; Binary Authorization on deploys | every artifact traceable to a commit and a run |
| Deploy | Cloud Deploy: dev, staging, production, with a manual approval on production | the web app and APIs move one stage at a time |
| Observability | Cloud Logging and Monitoring; CI dashboards for queue time, flake rate, cost per PR | the platform engineer sees trouble before developers do |

## How the lanes run

| Lane | Here |
|---|---|
| L0 fast | every push, spot pod, under 2 minutes |
| L1 PR | every PR update, spot pods in parallel, under 15 minutes; required check |
| L2 main | every merge, on-demand; failures page the owner |
| L3 nightly | native integration, Windows full suite, full Lean, mutation on changed crates; a flake opens a ticket with the run attached |
| L4 perf | one dedicated sole-tenant node, fixed machine type; results stored, compared with the last 30 runs |
| L5 research | scheduled with a declared budget per run; paid model calls need approval |

## Controls a company needs

- **Separation of duties.** Two-person review on main; the author of a change cannot approve it. Release approval is a named role.
- **Audit.** SOC 2-style evidence: who merged what, which run produced which artifact, which key signed it. Receipts go to an append-only bucket with retention lock.
- **Secrets.** Secret Manager, workload identity, no long-lived keys on runners.
- **Cost guardrails.** Budget alerts per lane; an enforced stop on L5 (alerts alone stop nothing), spot by default.
- **Disaster recovery.** Runner images and caches are rebuildable from the repository; nothing on a runner is precious.

## Rough cost

About $5k–15k a month in compute and storage, plus one platform engineer (or half of two). Around $150k–300k a year all in, roughly 2–3% of revenue.

## What this keeps from tier 1, and what it gives up

It keeps the lanes, the receipts, ephemeral clean machines and per-merge Windows parity. It gives up continuous mutation, Mathlib on every push and always-on research compute; those become nightly or budgeted runs.
