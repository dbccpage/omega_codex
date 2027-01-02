# Aleph Mathematical Discovery & Retrieval Infrastructure

**AuthorityEffect:** None. Every retrieval result, fingerprint match, vector neighbor, and paper bridge is a candidate pointer holding only on declared `Terms`. Verification rests strictly with Lean (`lake env lean`) and Rust (`cargo test --offline`).

## Modules

- [`census.py`](census.py): Read-only live PostgreSQL baseline audit (`omega_library` and `omega_memory`). Emits a fail-closed `PG_UNAVAILABLE` receipt if local PostgreSQL is stopped rather than substituting historical counts.
- [`inventory.py`](inventory.py): Deterministic source inventory of tracked `.lean` files under `fm/lean/Aleph`, `fm/lean/Math`, and `fm/lean/Sciences`. Default `--revision HEAD` mode reads immutable Git objects via `git ls-tree` + `git cat-file --batch`; optional `--worktree` mode explicitly checks `worktree_matches_index`.
- [`host_verifier.py`](host_verifier.py): Host-controlled Lean verifier (`execute_host_lean_verifier`) and typed verification-state firewall (`make_verification_fields`). Workers and source parsers cannot assert exit codes or `admission_status: "verified"`.
- [`extract_aleph_env.lean`](extract_aleph_env.lean) & [`lean_extract.py`](lean_extract.py): Extracts elaborated metadata from compiled `.olean` closures alongside nested-namespace-aware `source_parsed` Aleph declarations (`candidate` / `unknown` status) with independent `source_occurrence_id` and `elaborated_decl_id`.
- [`fingerprints.py`](fingerprints.py): Versioned `math_fingerprint_v1` schema computing 7 distinct fingerprints (`exact_source_hash`, `declaration_identity`, `alpha_normalized_type_hash`, `definition_body_hash`, `structural_pattern_hash`, `dependency_signature`, `embedding_text_hash`) and generating `candidate_unverified` `ComparisonObligation`s.
- [`dag_ext.py`](dag_ext.py): Extends `fm/lean/Aleph/Education/aleph_dag.json` (preserved untouched) to `aleph_declaration_dag_v2` typed mathematical knowledge multigraph with 16 edge kinds, `generated_fact` vs `proposed_semantic` provenance separation, explicit `fqn_to_node_ids` correspondences, conjunctive `InferenceNode` hyperedges, and 6 graph projections with explicit `acyclic_required` policies.
- [`embed_pilot.py`](embed_pilot.py): Append-only content-addressed shard embedding pilot (`BAAI/bge-small-en-v1.5`, `384`-d) keyed by `sha256(model | preprocessing | input_type | text)` with zero source-parser promotion.
- [`benchmark.py`](benchmark.py) & [`eval_questions_v1.json`](eval_questions_v1.json): Frozen 16-question benchmark (`8` `known_target`, `8` `holdout`) comparing lexical (A), dependency-neighborhood (B), structural fingerprint (C), vector (D), and abstaining RRF (E) with strict FQN/dot-suffix matching and matched-target hypothesis recall.
- [`woland_packet.py`](woland_packet.py): Builds 1,000–2,000 estimated-token Woland worker packets and logs outcomes bound exclusively to cryptographically verified `VerificationReceipt`s.
- [`campaigns.py`](campaigns.py): Generates Campaign 1/2 reports, paper-to-Lean-to-Aleph connections, 13-field IR families, and 8-branch scientific bridges.
- [`EXPANSION_PLAN.md`](EXPANSION_PLAN.md): Tiered, resumable expansion plan grounded in measured pilot throughput and storage.

## Lean 4 Verification Modules

- [`ObservationalAdequacy.lean`](../../../../fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean): Verified finite deterministic observational adequacy, `piN` monotonicity, coarsest adequate refinement, constructive `Fin m` stabilization bound `k <= m - c_0`, future equivalence, explicit induced transition on image, and sharpness witness.
- [`PartitionAppendObstruction.lean`](../../../../fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean): `partition_append_obstruction` states `O partitionWord (fun w => partitionWord (w ++ [7])) [7] [8]`. The report agrees on `[7]` and `[8]`, and `partitionWord [7, 7] ≠ partitionWord [8, 7]`.
- [`TransformationDescent.lean`](../../../../fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean): Common transformation-descent interface. The file declares `IterFamily` and `WordContextFamily`.

## Commands

```powershell
# 1. Live PostgreSQL census (re-run after starting postgresql-x64-19)
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.discovery.census --out omega_engine_applications/omega_codex_apps/codex_search/discovery/receipts/baseline_census_receipt.json

# 2. Full tracked Lean source inventory
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.discovery.inventory

# 3. Aleph declaration extraction + extended DAG + fingerprints
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.discovery.lean_extract
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.discovery.dag_ext

# 4. Declaration-aware local embedding pilot & frozen hybrid benchmark
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.discovery.embed_pilot
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.discovery.benchmark

# 5. Campaigns, IR families, scientific bridges, and Woland sample packets
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.discovery.campaigns

# 6. Targeted unit & receipt tests
py -3.12 -m pytest omega_engine_applications/omega_codex_apps/codex_search/discovery/test_discovery.py -q -p no:cacheprovider
```

