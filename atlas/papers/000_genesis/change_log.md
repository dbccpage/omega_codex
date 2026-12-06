# Change Log — Omega Codex Cosmos Atlas (`atlas/papers/000_genesis/`)

**AuthorityEffect:** None.
**Pinned Lean Toolchain:** `leanprover/lean4:v4.33.0` (`lean-toolchain`).

---

## Chunk 0.1 — 2026-12-06 (Review Corrections, Per-File Caller TSV, Custody Verifier & Recoverable Rejection Records)

- **Branch:** `genesis-cosmos-atlas-chunk-0-corrections` off merged Chunk 0 `origin/main` (`786d6cfd1f`).
- **Changeset (`3` verbatim rejection records committed, `1` Python verifier + `1` caller TSV added, `5` Chunk 0 `.md` files updated; `0` baseline legacy files modified or deleted):**
  1. **Three wording/preservation corrections:**
     - Split `PGM-031` out of the blanket withdrawal row in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) into `WITHDRAWN; FINITE DIFFUSION RETAINED` matching [paper/paper_claim_ledger.md#L144](paper/paper_claim_ledger.md#L144).
     - Clarified in Table B that $\neg Z(D(x, y)) \Rightarrow x \neq y$ (`noSameness_ne`) is the contrapositive of diagonal zero ($x = y \Rightarrow Z(D(x, y))$), not of $Z(D(x, y)) \Rightarrow x = y$.
     - Updated [docs/architecture_blueprint.md](docs/architecture_blueprint.md) line 19 from `0 custom declarations` to `0` custom `axiom` declarations.
  2. **Regenerated caller census & per-file TSV:** Re-ran the pinned `10f3346a48` census adding the `"000_genesis"` pattern, emitted [docs/caller_impact_audit.tsv](docs/caller_impact_audit.tsv) (`419` rows), and reconciled [docs/caller_impact_audit.md](docs/caller_impact_audit.md) with zero area truncation (`354` `editable_active` files across all `28` areas summing to `419` total).
  3. **Committed baseline vs. current-tree custody verifier:** Added [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py) separating Phase A (`10f3346a48` baseline parity) from Phase B (current-tree `2,537`-file preservation and Markdown hygiene checks).
  4. **Mandatory rejection records tracked in Git:** Added verbatim `documentation/grok_passes/` files (`grok_passes_0-4_results.md`, `grok_passes_5_plus_results.md`, `slice_1_tfq_0581_covering_bound.md`) and linked them directly from [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) and [docs/architecture_blueprint.md](docs/architecture_blueprint.md).

## Chunk 0 — 2026-12-06 (Corpus Census, Architecture Blueprint, Crosswalk, Open Register & Caller Audit)

- **Baseline:** Branched cleanly as `genesis-cosmos-atlas-chunk-0` from `origin/main` at `10f3346a481c132021f9f1745357cba772fbfb43` (`Record why the GRH error budget is paid once (#1025)`).
- **Changeset (`7` new files added under `atlas/papers/000_genesis/`, `0` files modified, `0` files deleted):**
  1. [docs/architecture_blueprint.md](docs/architecture_blueprint.md) — 10-root authorized source corpus table (excluding `education/9_omega_engine_documentation/`), 8-chapter unified `paper.md` outline (`U0` -> WDP), target `lean4/` module DAG (`Ch01`–`Ch08` + `Audit`), target `code/` layout, and 6-chunk stop-and-PR schedule.
  2. [docs/provenance_crosswalk.md](docs/provenance_crosswalk.md) — Subtree custody summary (`2,537` files, `17,572,063` bytes across `11` top-level entries under `atlas/papers/000_genesis/`) and Chunk 5 cutover checklist.
  3. [docs/provenance_crosswalk.tsv](docs/provenance_crosswalk.tsv) — Deterministic 1-to-1 per-file manifest (`2,537` data rows + header) recording path, legacy subtree, `git_blob_sha1`, byte size, Chunk 5 disposition, target chunk, and rationale.
  4. [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) — Anti-inflation firewall consolidating withdrawn proposals, witnessed refutations (`G3`, `TFQ-0520`, `SnCarrier`, `TFQ-0581`, `TFQ-0570`, five `14/5` CHSH objects, `TFQ-0555`, off-line zeta `s = 3/4`, Gate E), open obligations (`OWE-05`, `02_genesis_original_open`, `S(2)->S(3)`, `15` partial pin `e38945d` seeds, `GEN-WDP-O01..O05`, `OWE-4264`, `OWE-350`, `R7`/`IMG-10`), and `Classical.choice` dependency boundaries.
  5. [docs/caller_impact_audit.md](docs/caller_impact_audit.md) — Full-repo reference census (`395` matching files classified into `347` `editable_active`, `26` `frozen_or_hash_locked`, `18` `internal_000_genesis_other`, `2` `generated_inventory_or_manifest`, `2` `excluded_education_9_out_of_scope`, `1` `internal_000_genesis_tests`), flagging the `16` high-priority Rust/Python/Lean/script callers to update before Chunk 5 cutover.
  6. [claim_ledger.md](claim_ledger.md) — Canonical 5-field claim record schema and reserved `GCA-C1-*`..`GCA-C8-*` bands (`0` premature `DERIVED` claims).
  7. `change_log.md` — This Chunk 0 log.
- **Note on Legacy Subtrees:** All pre-existing files under `atlas/papers/000_genesis/` (`000_u0_eschaton/`, `001_pregenesis_mssn/`, `002_sn_mssn/`, `003_u1_genesis/`, `004_genesis_ongoing/`, `paper/`, `code/`, `docs/`, `lean4/`, `README.md`, `.gitkeep`) are preserved unmodified in Chunk 0; earlier monograph revision history remains in [paper/paper_change_log.md](paper/paper_change_log.md) until Chunk 5 cutover.
- **Next Gate:** Review and merge Chunk 0 PR #1 to `main`, then branch `genesis-cosmos-atlas-chunk-1` off updated `origin/main` to begin Chunk 1 (`Ch01`–`Ch02` Lean + finite controls + Chapters 1–2 of `paper.md`).

---

## Claim Hygiene Summary

1. **What it supports:** Accurate, complete accounting of Chunk 0's `7` additive documentation/manifest files and `0` deletions or modifications on branch `genesis-cosmos-atlas-chunk-0`.
2. **What it does not support:** Completion of any Chunk 1–5 deliverable, Lean compilation of planned modules, or resolution of any open obligation.
3. **Narrowest defensible claim:** Chunk 0 delivers a self-contained planning, custody, open-obligation, and caller-impact baseline ready for PR #1 review.
4. **Next test needed:** Run `verify_chunk0.py` alongside `check_slices.py` and `test_verify.py` before committing and opening PR #1.
