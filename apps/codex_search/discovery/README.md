# Aleph Mathematical Discovery & Retrieval Infrastructure

**AuthorityEffect:** None. Every retrieval result, fingerprint match, vector neighbor, and paper bridge is a candidate pointer holding only on declared `Terms`. Verification rests strictly with Lean (`lake env lean`) and Rust (`cargo test --offline`).

## Modules

- [`census.py`](census.py): Read-only live PostgreSQL baseline audit (`omega_library` and `omega_memory`). Emits a fail-closed `PG_UNAVAILABLE` receipt if local PostgreSQL is stopped rather than substituting historical counts.
- [`inventory.py`](inventory.py): Deterministic source inventory of tracked `.lean` files under `fm/lean/Aleph`, `fm/lean/Math`, and `fm/lean/Sciences` via `git ls-files -s`. Distinguishes exact SHA-256 duplicates from separate source occurrences.
- [`extract_aleph_env.lean`](extract_aleph_env.lean) & [`lean_extract.py`](lean_extract.py): Extracts elaborated metadata (`elaborated_type`, `statement_deps`, `proof_deps`, `typeclass_params`, `universe_params`, `transitive_axioms` via `Lean.collectAxioms`, `reducibility`) from compiled `.olean` closures, merged with `source_parsed` Aleph declarations (`kernel_verified: false`).
- [`fingerprints.py`](fingerprints.py): Versioned `math_fingerprint_v1` schema computing 7 distinct fingerprints (`exact_source_hash`, `declaration_identity`, `alpha_normalized_type_hash`, `definition_body_hash`, `structural_pattern_hash`, `dependency_signature`, `embedding_text_hash`) and generating `candidate_unverified` `ComparisonObligation`s.
- [`dag_ext.py`](dag_ext.py): Extends `fm/lean/Aleph/Education/aleph_dag.json` (preserved untouched) to `aleph_declaration_dag_v1` with 16 edge kinds, `generated_fact` vs `proposed_semantic` provenance separation, conjunctive `InferenceNode` hyperedges, and 6 graph views.
- [`embed_pilot.py`](embed_pilot.py): Content-addressed local `BAAI/bge-small-en-v1.5` (`384`-d) embedding pilot across Aleph, 8 `Math` subjects, PR #1254 LLR, BQNF contracts, and `PhaseKernels` donors.
- [`benchmark.py`](benchmark.py) & [`eval_questions_v1.json`](eval_questions_v1.json): Frozen 16-question benchmark (`8` `known_target`, `8` `holdout`) comparing lexical (A), dependency-neighborhood (B), structural fingerprint (C), vector (D), and hybrid RRF (E).
- [`woland_packet.py`](woland_packet.py): Builds 1,000–2,000 estimated-token Woland worker packets and appends verifier-bound outcomes without self-promotion.
- [`campaigns.py`](campaigns.py): Generates Campaign 1/2 reports, paper-to-Lean-to-Aleph connections, 13-field IR families, and 8-branch scientific bridges.
- [`EXPANSION_PLAN.md`](EXPANSION_PLAN.md): Tiered, resumable expansion plan grounded in measured pilot throughput and storage.

## Lean 4 Verification Modules

- [`ObservationalAdequacy.lean`](../../../fm/lean/Aleph/Discovery/ObservationalAdequacy.lean): Verified finite deterministic observational adequacy, `piN` monotonicity, coarsest adequate refinement theorem, and one-step/all-step stabilization.
- [`PartitionAppendObstruction.lean`](../../../fm/lean/Aleph/Discovery/PartitionAppendObstruction.lean): Verified obstruction `K [7] = K [8]` vs `K [7, 7] != K [7, 8]` / `K [8, 7]` and dictionary-preserving `LLR` reconstruction.

## Commands

```powershell
# 1. Live PostgreSQL census (re-run after starting postgresql-x64-19)
py -3.12 -m apps.codex_search.discovery.census --out apps/codex_search/discovery/receipts/baseline_census_receipt.json

# 2. Full tracked Lean source inventory
py -3.12 -m apps.codex_search.discovery.inventory

# 3. Aleph declaration extraction + extended DAG + fingerprints
py -3.12 -m apps.codex_search.discovery.lean_extract
py -3.12 -m apps.codex_search.discovery.dag_ext

# 4. Declaration-aware local embedding pilot & frozen hybrid benchmark
py -3.12 -m apps.codex_search.discovery.embed_pilot
py -3.12 -m apps.codex_search.discovery.benchmark

# 5. Campaigns, IR families, scientific bridges, and Woland sample packets
py -3.12 -m apps.codex_search.discovery.campaigns

# 6. Targeted unit & receipt tests
py -3.12 -m pytest apps/codex_search/discovery/test_discovery.py -q -p no:cacheprovider
```
