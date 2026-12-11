# Claude handover: finite cochain protocol experiment

> Storage update (2026-11-09): the intact `evidence/finite_cochain_v8/` package referenced below now lives at `omega_engine_operations/evidence/finite_cochain_v8/` from the repository root. All evidence and archive bytes are unchanged; the relocation witness is `omega_engine_operations/documentation/ci_repair/native_layout_relocations.json`.

Prepared 2026-11-09. The user requested completion of this testing round, a commit/PR, and a handover because their Codex token quota is nearly exhausted. Do not expand scope or start another paid study automatically.

**Completed:** 80 tasks Ã— 3 arms, 613 main calls, plus 53 pilot calls. Every arm scored 0/60 correct determined answers and 0/20 certified refusals. No live accepted proposal reached challenge. The preregistered win rule was not met; all arms are at an empirical floor. Main usage-rated cost was $0.705339; both pilots plus main were $0.763717. With the conservative $2 prior-thread reserve, $2.763717 is accounted for in the plan, below the $5 cap. All study actions settled. Full raw-policy/native/accounting replay and independent shadow checks passed, with zero checker disagreements; 195 regression tests passed. The original pilot and all 240 main sessions also replayed using their respective extracted source snapshots with no ambient Omega modules or provider calls.

## Read first

- `finite_cochain_v8_results.md`: final measured outcomes, costs and interpretation.
- `finite_cochain_v8_protocol.md`: preregistration and the single documented mechanical pilot amendment.
- `evidence/finite_cochain_v8/custody.json`: archive identities, hashes, source commits and validation receipts.
- `evidence/finite_cochain_v8/main.audit.json`: per-task outcomes and independent/accounting replay.
- `finite_qm_preflight_review_20261109.md`: earlier driver repair and its narrower evidence boundary. Its historical NOT_ADMITTED status was accurate then; do not rewrite it.

This work is on `codex/finite-cochain-v8-study`, based on main after PRs #1546 and #1548 merged. The v8 provider-ready freeze is source commit `86897daa4` (full hash in its manifest). No merge or deployment is authorized by this handover.

## What was implemented

The protocol checker is `omega_engine_pfp/infrastructure/finite_cochain_protocol.py`. G3 composes the existing exact native checker in `omega_engine/crates_rs/omega_symbol_game_runtime/src/cochain.rs`. G4 requires two admissible, independently certified completions with different requested values for UNKNOWN; a SOLVED answer with missing coordinates must certify that those coordinates are coboundary-neutral. G5 confines the claim to the supplied finite carrier. This does not derive Hilbert space, the Born rule, or quantum mechanics generally.

The public participant compiler is `infrastructure/finite_cochain_study_prompts.py`. The private generator/cycle oracle is `infrastructure/finite_cochain_study_tasks.py`. Only the `public_task` object is serialized to model requests. Private decompositions, labels, answers and reference witnesses are excluded. The paid runner does not open private oracle files. The 80 tasks include 20 underdetermined cases and 10 determined cases with harmless missing data. There is no host-solved answer graft.

The three policies are `use_cases/finite_qm_workflow.py` and `use_cases/finite_cochain_study.py`. The live/replay port is `infrastructure/adapters/finite_cochain_study.py`. Billing and HTTP remain in the canonical accounted Anthropic gateway; do not add a second sender or invented zero-cost path. The orchestration and offline audit are `infrastructure/finite_cochain_study_run.py` and `infrastructure/finite_cochain_study_evidence.py`; entry point: `python -B -m omega_engine_pfp.entrypoints.cli.finite_cochain_study`.

All arms used direct Anthropic `claude-haiku-5-5`, thinking disabled, sampling parameters omitted, 3000 output tokens per call, at most four model calls and twelve native certificate queries per task/arm. A has an application-level CHECK/FINAL tool interface; it is a real host checker dispatch, **not Anthropic native tool calling**. B does derive/check/up to two repairs/challenge; Bminus disables terminal refusal and challenge. This is a combined ablation, not independent attribution of each stage. Equal ceilings do not imply equal actual calls or costs.

## Evidence and replay

The first pilot failed mechanical admission. Its complete immutable archive is `evidence/finite_cochain_v8/pilot0-preserved.zip`. The provider-format amendment applied the same structured-output grammar to all arms, retained the strict local scorer and identical public tasks, and spent only the already allocated second pilot allowance. No main outcomes were available when that amendment was made.

The complete amended freeze/run archive is `evidence/finite_cochain_v8/study.zip`. Both archives have an `export_inventory.json` with every member SHA-256. Source is retained in `source.base64.json`; this is provenance, not a hermetic Python installation. The Windows native executable is packed and hash-bound. Python/dependency versions are in the freeze manifest. Do not describe this evidence ZIP as a standalone cross-platform release.

Primary and mirror artifact roots remain outside the checkout under:

`C:\Users\a343o\.codex\visualizations\2026\11\08\01a1b8dc-56b4-75f0-af37-c8e2d9ec9453`

The original roots are `finite-cochain-v8-primary` / `finite-cochain-v8-mirror`; the amended roots are `finite-cochain-v8-structured-primary` / `finite-cochain-v8-structured-mirror`. Preserve all four and all v4â€“v7/preflight evidence. Never recursively delete experiment folders because of their language, source snapshots, or ignored status.

Offline audit reconstructs every participant request/binding from public input, reruns policies and the native checker from raw provider replies, compares exact receipts/summaries, verifies private graph/cycle truth independently, and audits quotes, usage-rated charges, SQLite claims and mirrored wire bytes. It does not ask a model to grade itself. Audit outputs use exclusive writes: for a repeat full audit, work on fresh extracted copies and keep their original `audit.json`/`admission.json` separately for comparison; do not overwrite the preserved evidence roots. Check out the frozen source or verify its hashes before replay. An existing audit file intentionally refuses a second write.

For regression tests, use the full existing environment at `C:\Users\a343o\source\repos\anomalon\.venv\Scripts\python.exe`, and set `OMEGA_SYMBOL_GAME_HOST` to the packed executable or the existing `omega_engine\crates_rs\target\ab_workbench\debug\omega_symbol_game.exe`. Native binary SHA-256 is `fe75139bd945fc31de5237a65d7f67d0ea0e9d7b4fa91b70c327726fab58291f`. The final relevant run passed 195 Python tests with no skips, including all 80 positive controls, adversarial mutations, fixture provider accounting, replay and export tampering. No new giant Rust build is needed; disk space is low.

The packed executable is the earlier preflight build. Its owning cochain Rust source is unchanged and hash-pinned; it was not rebuilt from the v8 commit after unrelated main changes. Do not claim whole-binary build reproducibility from that commit.

## Limits and next decision

Read the final results before proposing any next experiment. A failed or floor-bound result is not proof of general ineffectiveness; a finite checked result is not proof of general prompt quality. Keep first-attempt correctness, mathematical acceptance before challenge, final protocol acceptance and certified refusal separate. Do not count a model's UNKNOWN declaration as a certified refusal. An unresolved model challenge is residual; an independently demonstrated checker contradiction is a study-stopping defect.

Usage-rated costs use pinned official short-context rates. They are estimates, not per-call vendor dollar receipts or invoice reconciliation. The $5 total plan reserved $2 for prior thread/app work and at most $2.90 in new scopes, with $0.10 headroom. A reserve is not a claim that it was billed. No keys or .env files belong in evidence, prompts, PR text or chat. The user chose Claude via Anthropic explicitly; do not silently switch back to OpenRouter or DeepSeek.

Useful next hypotheses, subject to fresh authorization and preregistration: compare a stronger model on a tiny disjoint calibration, add equally available arithmetic/code-execution tools to all arms, and expose bounded candidate-specific check residuals without computing or leaking the sought optimum. The existing A tool is text dispatched by the host; native vendor tool support would require changes in the canonical Woland request/transport owners. Avoid attaching expected answers or reference witnesses as an apparent improvement. Do not retune the scorer or reinterpret this held-out run as a new pilot.

## Copyable prompt for Claude

```text
Continue the Anomalon finite-cochain v8 work on codex/finite-cochain-v8-study. First read omega_engine_pfp/documentation/CLAUDE_HANDOVER_FINITE_COCHAIN_V8.md, finite_cochain_v8_results.md, finite_cochain_v8_protocol.md and evidence/finite_cochain_v8/custody.json. Inspect the current Git/PR state and repository instructions; preserve all existing changes and v4â€“v8 evidence.

Audit the completed experiment and explain its actual evidence boundary. Trace the public-only participant assembly, native G1â€“G5 checks, independent private cycle oracle, canonical provider accounting and raw-wire replay. Distinguish final protocol acceptance from pre-challenge mathematical correctness and uncertified declarations of UNKNOWN. Read the raw failures before suggesting a repair. The model is Claude through Anthropic; no OpenRouter calls are authorized by this handover. Do not expose the local key or put .env in artifacts.

Do not run another paid experiment, merge, publish a release, delete evidence, change the held-out scorer, or prefill sought answers. Give the user a short assessment and a concrete, bounded next test proposal with equal tools/resources across arms, fresh tasks, cost/stop limits and an explicit decision rule. Preserve this round's negative or inconclusive outcomes without recasting them as successes.
```
