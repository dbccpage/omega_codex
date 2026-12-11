# Resumable Expansion Plan for the Full Lean Estate

**AuthorityEffect:** None.

## 1. Grounded Pilot Measurements

From `receipts/lean_inventory_receipt.json` and `receipts/embedding_pilot_receipt.json`:

- **Tracked Lean estate:** `191,767` files (`191,762` distinct SHA-256 hashes), `4,100,629` source-parsed declarations across:
  - `fm/lean/Aleph`: `711` files, `23,420` declarations
  - `fm/lean/Sciences`: `166` files, `5,918` declarations
  - `fm/lean/Math`: `190,890` files, `4,071,291` declarations
- **Pilot embedding performance (`BAAI/bge-small-en-v1.5`, 384-d, CPU FastEmbed):**
  - Cold pass (`1,072` vectors): `162.4 s` (`6.6 vecs/s`)
  - Warm incremental batch (`39` new PR #1254 vectors + `1,072` cache hits): `3.51 s` (`11.11 vecs/s`)
  - Compressed `.npz` cache footprint: `1,595,023` bytes for `1,111` vectors (`~1,436 bytes/vec`); raw PostgreSQL `halfvec(384)` payload is `768 bytes/vec` plus HNSW index overhead.

## 2. Benchmark Justification Before Scaling

From `receipts/hybrid_benchmark_receipt.json` (`16` frozen questions: `8` `known_target`, `8` `holdout`):

- `D_vector_bge_small` achieved the highest overall Recall@5 (`0.875` vs `0.8125` for `A_lexical`) and outperformed `A_lexical` on the holdout split (`0.75` vs `0.625` Recall@5, `0.5833` vs `0.5429` MRR, and `0.9375` vs `0.875` hypothesis recall@10).
- `E_hybrid_rrf` with equal weights across all four lanes scored `0.75` Recall@5 and `0.8125` Recall@10 because `B_dependency_neighborhood` (`0.375`) and `C_structural_fingerprint` (`0.4375`) diluted lexical + vector ranks when holdout queries lacked explicit seed FQNs. Weighted or conditional RRF (using B/C when seeds/tags are explicit) should be evaluated on a separate second holdout set before adjusting weights.

## 3. Tiered Resumable Queue

Full-estate embedding (`4,071,291` Math declarations) at `6.6 vecs/s` on single-process CPU would take `~171.3` hours and `~5.84 GB` of compressed `.npz` cache. Uncontrolled full-estate backfilling is therefore **prohibited**. Expansion proceeds in four gated, content-addressed tiers (`receipts/expansion_queue_spec.json`), keyed by `embedding_text_hash` with batch checkpoints every `128` declarations:

| Tier | Scope | Est. Declarations | Est. CPU Time (`6.6 v/s`) | Est. Cache | Gate |
|---|---|---:|---:|---:|---|
| **Tier 1** | Aleph active frontiers (`0.0.0.0.*`, `0.2.3.1.0.*`, `0.8.1.0.*`, `1.1/1.2.*`, `Discovery`) | ~2,500 | ~6.3 min | ~3.6 MB | Recall@5 >= 0.80, Holdout MRR >= 0.55 |
| **Tier 2** | Full `fm/lean/Aleph` (`23,420`) + `fm/lean/Sciences` (`5,918`) | 29,338 | ~74.1 min | ~42.1 MB | Zero silent hypothesis truncation; cache reuse verified |
| **Tier 3** | Targeted `fm/lean/Math` campaign closures (`PhaseKernels`, `Quotient`, `Congruence`, `Automata`, `Markov`) | ~120,000 | ~303 min | ~172 MB | Positive donor-retrieval uplift over lexical baseline |
| **Tier 4** | Full `fm/lean/Math` (`4,071,291` declarations) | 4,071,291 | ~171.3 hr | ~5.84 GB | Explicit human authorization + DirectML/GPU or PG `embed_job` worker |

## 4. PostgreSQL Integration Policy

- Do **not** alter or re-embed existing `omega_library` literature works (`work.kind IN ('paper', 'lean', 'derivation')`).
- Keep `apps/codex_search/state/pilot_embeddings_cache.npz` and `lean_source_inventory.jsonl.gz` in local gitignored state until a schema additive migration for declaration-level `omega_library` rows (carrying Git revision, `declaration_identity`, and `embedding_text_hash`) is explicitly approved and tested against live `postgresql-x64-19`.
