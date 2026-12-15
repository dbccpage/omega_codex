# Matryoshka Distillation Plan v1.3 — Woland Retinue Amended

> **Execution schedule:** [`WOLAND_RETINUE_DONE.md`](WOLAND_RETINUE_DONE.md) is the only wave schedule. This file remains the invariant source. It does not authorize a sprint or an archive move.

**AuthorityEffect:** None.  
**Decision:** `AMEND` (five-source offline baseline + separate Retinue inventory; model-generated consolidation remains held pending calibration and negative controls).  
**Primary index:** `experiments/anomalon/omega_engine_moscow/_omega_engine_files_sorted.tsv`  
**Optional `--extra-roots` (read in place, flagged `origin_is_extra_root`, no automatic retirement):** `anomalon/omega_engine`, `src/rust/omega_engine`, `.agents`  
**Runner:** `experiments/anomalon/omega_engine_moscow/analyze_routine/matryoshka_distill.py` (`RUNNER_VERSION = "v1.3"`, identified alongside `runner_sha256` and per-input digests).

## Core Separation Principle

Report three outcomes separately and never conflate them:

1. **Source coverage** (`manifest_files`, `manifest_segments`, `scheduled_files`, `scheduled_segments`, `run_completeness: FULL | PARTIAL`).
2. **Faithful recovery** (citation integrity, modality preservation, dissent/exclusion retention, calibration against held-out baselines).
3. **Operational readiness** (declared mission profile, observed role participation, bound gate receipts, `NOT_APPLICABLE` exclusions, replay under pinned checkers).

## Wave Order Amendment

1. **Wave 0 (Calibration Baseline, `--wave 0`):** Strictly the `5` surviving original `omega_engine/moscow/*` docs, extra roots rejected, `A`–`E` cumulative checkpoints (`--stop-after {l0,l1,l2,l3,l4}`) frozen before scoring. Rejects empty L1 extraction on this non-empty corpus. Compares `002` and `003` only post-hoc (never fed back into L1–L4, and neither are review/register documents).
2. **Separate Retinue Inventory (before broad Waves 1–3):**
   - Start directly from `wolands_retinue.yaml` (`22` active IDs; the repo-root file `src/rust/omega_engine/woland_v013/src/roster.rs` was removed; `26` character/framing sketches; `3` inactive antipatterns + `1` framing label), `gates/gate_register.yaml` (`35` gates: `22` primary, `10` intergates, `3` empirical, all `AuthorityEffect: None`), `scenes/` (`10` v0.5.0 scenes), solver, outline, integration notes, tests, and the three live roots (`origin_is_extra_root` informational only).
   - Keep generated `/runs/` trees out of extraction; include selected historical receipts by hash in a separate evidence inventory.
   - Preserve source vs resolved endpoint IDs (`IG-07`/`IG-08` raw `PFP-07-MASTER` -> `retinue_gate_integration.md#L76` `PFP-07-THE-MASTER`) and naming/role profile boundaries (Margarita, Abadonna, Georges/Mikhail Bengalsky).
   - **First end-to-end acceptance case:** `IG-10` (Bezdomny -> Woland) against `payload_contract.py#L56` with pinned replay + 4 mutation controls (1-byte candidate edit, omitted receipt, `PASS` assertion substitute, dropped summary field).
3. **Waves 1–3:** Proceed only after Wave 0 calibration and Retinue checks are reviewable.

## Amended Invariants (`M-01`–`M-08`)

- **M-01 (Isolation):** Shared selection/validation across `cmd_plan` and `cmd_run`; Wave 0 rejects extra roots, requires exact `WAVE0_PATHS` and full segment coverage (`PARTIAL` when `--max-batches` trims work), and rejects empty extraction.
- **M-02 (Custody):** Manifests and caches pin `git_head`, `runner_version`, `runner_sha256`, `input_sha256`, full canonical records (`id`, `statement`, `modality`, `status`, `sources`), parameters, and model lists; unsnapshotted dirty inputs fail closed.
- **M-03 (Authority):** Default to `RECOVERED` with unresolved obligation; `VERIFIED` requires a pinned non-`.md` receipt, trusted executed `procedure`, `PASS` outcome (rejecting `"example only"` docs), `source_revision`, and claim/source binding. `CORROBORATED` requires declared independent `lineage_id`s.
- **M-04 (Descent):** Every L4 invariant requires resolved group `parent_ids` and pinned spans; `high_value_mechanisms` and `cross_structure_contradictions` require sourced dicts with non-empty `paths` lists.
- **M-05 (Conservation):** Every fold receipt reports `partition_valid`, `lineage_valid`, and `has_unresolved_debt` separately across $X_i = K_i \dot\cup M_i \dot\cup C_i \dot\cup E_i$, quarantining orphans and carrying missing items forward into KWIO.
- **M-06 (Provenance):** `duplicate_sha256` exclusions record `path`, `origin_root`, `ancestry`, `lineage_id`, `retained_path`, `retained_ancestry`, and `sha256`.
- **M-07 (Modalities):** `infer_modality` classifies `/tests/` and code extensions (`.py`, `.rs`, `.lean`, `.toml`, `.ts`, `.js`) before receipt patterns; merges reject mixed modalities or dropped parent sources.
- **M-08 (Independence):** Tracks the set of all contributing L2 models (`models_used`, including recursive subfolds and cache hits) and excludes the union of their families from L3 audits.

## Exit Criteria & Disposition

1. Offline probes (`probe_runner.py`) + unit/regression tests pass with zero external calls.
2. Calibration freeze + span audit + Retinue inventory disposition closure (`KWIK` vs `KWIO`).
3. No source retirement, antibody promotion, or authority change follows from distillation.
