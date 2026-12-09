# Tier 4: the poor man's version, what we have now

AuthorityEffect: None. Design note. GitHub's plan limits and prices change; check the current billing page before relying on a number here. Adopt together with [Production Minimum](00_production_minimum.md), which says what has to pass before a release.

## The idea

No money goes to CI. The repository already holds the record that matters: `pr_fast_gate.py` decides what a change touches, and its receipt, not a GitHub check, is the evidence. Hosted Actions are a convenience to keep inside the free allowance. Heavy lanes run where compute is already paid for: the Claude cloud container for this project's threads, and the laptop for whatever fits.

There are two halves: the poor man's GitHub, and the poor man's laptop.

## Part A: the poor man's GitHub

### Rules

1. **Keep PR-triggered work small, and know what it is.** Today these start on a PR:
   - `pr-fast.yml` on every PR. It installs Rust 1.97.0 and runs a release-mode census, so it is not cheap. When the plan selects integration, it also calls `provider-contracts.yml`, which can include a Windows job.
   - `symbol-game-docs.yml` when PFP or Symbol Game paths change.
   - `oeop-trace-crash.yml` when operad, ROP or packaging paths change; its matrix includes `windows-latest`.

   `symbol-game-pr.yml` runs on a nightly schedule and uses minutes every night. `release-verification.yml` and `wdp-paper-contract.yml` are manual. The target is a cheap P0 router on every PR and everything expensive behind it.
2. **Cancel superseded runs.** `concurrency: cancel-in-progress` (already in `pr-fast.yml`) so a new push kills the old run instead of paying for both.
3. **Linux by default.** Windows minutes count double and macOS ten times on private repositories. Move the Windows matrix entries in `oeop-trace-crash.yml` and `provider-contracts.yml` behind a manual trigger; `release-verification.yml` (Windows) stays manual, before a release.
4. **Cache, but small.** The Rust cache stores integrity tools only (`cache-targets: false`, as now). Caches count against storage.
5. **Thread caps.** `CARGO_BUILD_JOBS=2`, `CARGO_PROFILE_DEV_DEBUG=0`, single-threaded BLAS (all already in `pr-fast.yml`) so jobs fit the 2-core standard runner and do not time out.
6. **Find out why Actions fails before adding workflows.** The 35 most recent runs reported failure, with failed jobs showing no executed steps. Billing, permissions, runner availability and configuration are all possible; the cause is not established. For development, the fast-gate receipt stays the record. For a release it is not enough: see Production Minimum.
7. **`RED_ON_BASE` is not a pass.** The fast gate does not block on a failure that also fails on base. That suits a PR, not a release candidate.

### The allowance

Public repositories get standard hosted runners free. The Anomalon repository is private, so its allowance depends on the owner's plan (GitHub Free listed 2,000 included minutes at the time of writing; Pro more), and runs stop when it is spent. A 15-minute L0 run on every push of a busy day can use a tenth of a month's allowance, which is why rule 1 matters.

### Free compute outside GitHub, if wanted

A self-hosted runner can point at any machine; its minutes have not counted against the allowance (check the current terms), but the machine and its upkeep still cost. It must be ephemeral and limited to trusted branches: PR code can take over a persistent runner. Two zero-cost hosts exist: the laptop (Part B), and an always-free Arm VM from a cloud provider that offers one. The second adds another vendor, which the author prefers to avoid; it is listed, not recommended.

## Part B: the poor man's laptop

The laptop is a Windows machine with Docker and Ubuntu (WSL2), and not enough CPU or RAM for the full suites. The goal is to keep it usable while tests run.

### Fence the resources

`%UserProfile%\.wslconfig`:

```ini
[wsl2]
memory=8GB        # leave the rest for Windows
processors=4      # half the cores, so the desktop stays responsive
swap=8GB
```

Run Docker Engine inside the Ubuntu WSL distribution rather than Docker Desktop if Desktop's overhead is a problem; either way containers then live inside the same 8 GB fence.

### Run less

| Instead of | Run |
|---|---|
| the whole Rust workspace | `python -m anomalon.omega_engine.operations.use_cases.cicd.pr_fast_gate --base origin/main` and the crates `impacted_crates.py` selects |
| `cargo test` with defaults | `CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 cargo test -p <crate>`; one shared `CARGO_TARGET_DIR`; sccache on local disk |
| every pytest suite | the selected files, `pytest -x -q`, `--lf` on re-runs; native suites only when their code changed |
| full Lean | only touched modules, core Lean (Mathlib does not fit) |
| Redis Cluster always on | one Postgres (with wal2json) and one Redis; start the six-node cluster only for the cluster tests |

For a throwaway test database only, Postgres can run with `fsync=off` and `full_page_writes=off` to cut disk I/O. Never for tests about restart, crash or durability: those need the real settings.

### Run it later

- Long lanes go overnight through Windows Task Scheduler or cron inside WSL, one at a time behind a lock, at low priority (`nice -n 19 ionice -c3`).
- Clean the Rust target directory weekly; it grows by tens of GB.
- Keep thread caps (`OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`) set in the shell profile.

### Write tests that survive a slow machine

A weak machine is the best test of a timing assumption. A test that asserts "done within 30 seconds" measures the laptop, not the code. Bound progress, not elapsed time, as the smplcache catch-up fix does (10 seconds with no progress fails; a slow machine that keeps progressing passes).

## Where each lane runs today

| Lane | Where | Receipt host class |
|---|---|---|
| P0/L0 fast | hosted `pr-fast.yml` (currently failing, cause unknown), and locally before pushing | `github-hosted`, `laptop` |
| P1 product | **no GitHub job yet**; `npm test`, lint and tsc run locally or in the cloud container | `laptop`, `cloud-container` |
| L1 PR | the Claude cloud container (4 cores, ~15 GB) in the thread doing the work | `cloud-container` |
| L2 main | cloud container, on request | `cloud-container` |
| L3 nightly | laptop overnight, for the Docker-dependent tests the container cannot run | `laptop` |
| L4 perf | not run; numbers from these machines are not comparable | none |
| L5 research | on the author's go only; paid calls need explicit approval | per run |

## The first step up

When there is a salary: [Tier 3](03_jeremy_has_a_job.md). The lanes, receipts and test rules above carry over unchanged; only the hosts move.
