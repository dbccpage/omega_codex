# Resumable Expansion Plan for the Full Lean Estate

**AuthorityEffect:** None.

## 1. Grounded Pilot Measurements

From `receipts/lean_inventory_receipt.json` and `receipts/embedding_pilot_receipt.json`:

- **Tracked Lean estate (at immutable revision `997ce931de`):** `191,769` files (`191,764` distinct SHA-256 hashes, `0` blob-byte mismatches), `4,100,669` source-parsed declarations across:
  - `fm/lean/Aleph`: `713` files, `23,460` declarations
  - `fm/lean/Sciences`: `166` files, `5,918` declarations
  - `fm/lean/Math`: `190,890` files, `4,071,291` declarations
- **Pilot embedding performance (`BAAI/bge-small-en-v1.5`, 384-d, CPU FastEmbed, append-only `.npz` shards):**
  - `1,157` occurrences (`1,157` model/preprocessing/text-bound `vector_id`s across `19` append-only shards): `141.18 s` (`~8.2 vecs/s` on CPU).
  - Append-only shards eliminate the $O(N^2 / B)$ full-cache rewrite bottleneck; PostgreSQL `math.*` tables remain the target durable store once `postgresql-x64-19` is running.

## 2. Benchmark Justification Before Scaling

From `receipts/hybrid_benchmark_receipt.json` (`16` frozen questions: `8` `known_target`, `8` `holdout`, strict exact/dot-suffix matching, matched-target hypothesis recall):

- `D_vector_bge_small`: overall Hit@5 `0.8125`, Hit@10 `0.8125`, multi-target Recall@10 `0.6146`; holdout Hit@5 `0.625`, MRR@10 `0.375`, matched-target hypothesis Recall@10 `0.75`.
- `A_lexical`: overall Hit@5 `0.75`, Hit@10 `0.8125`, multi-target Recall@10 `0.5833`; holdout Hit@5 `0.50`, MRR@10 `0.3616`, matched-target hypothesis Recall@10 `0.75`.
- `E_hybrid_rrf_abstaining` (with lane abstention thresholds): overall Hit@5 `0.75`, Hit@10 `0.8125`, holdout Hit@5 `0.625` (matching vector and beating lexical's `0.50`), MRR@10 `0.3063`, matched-target hypothesis Recall@10 `0.75`.
- Next retrieval science step: build an independent second evaluation set and measure downstream verified proof completion before scaling beyond Tier 1.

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
- Keep `omega_engine_applications/omega_codex_apps/codex_search/state/pilot_embeddings_cache.npz` and `lean_source_inventory.jsonl.gz` in local gitignored state until a schema additive migration for declaration-level `omega_library` rows (carrying Git revision, `declaration_identity`, and `embedding_text_hash`) is explicitly approved and tested against live `postgresql-x64-19`.

