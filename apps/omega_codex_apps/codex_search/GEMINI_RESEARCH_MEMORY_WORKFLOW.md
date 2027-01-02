# Gemini Research Memory & Execution Workflow

- **Location:** `omega_engine_applications/omega_codex_apps/codex_search/GEMINI_RESEARCH_MEMORY_WORKFLOW.md`
- **Target Audience:** Gemini IDE/CLI sessions, Woland/Swarm worker seats, and human engineers across `omega_codex`, `theory_of_finite_quantum_mechanics`, and `anomalon` (Omega Engine)
- **AuthorityEffect:** `None` (Every indexed row, FTS hit, vector neighbor, and model synthesis is a candidate pointer. A result holds only on declared `Terms` via `holds_on` / `supplies_terms` and requires a passing host `Receipt` from Lean `4.33.0`, Rust `cargo test --offline`, or `omega_symbol_game`.)

---

## 1. Why This Workflow Exists

When the full estate—`4,790` canonical DAG nodes (`dag/derivation_dag.json`), `11,223` files under `dag/derivations/`, `8,357` files under `atlas/papers/`, `9,006` external papers in `C:\.ana\library`, `5,038` Lean 4 files (`lean4/`), and `5,714` Rust files (`code/rust/`)—is indexed across **PostgreSQL (`omega_memory.*`)**, **lexical Full-Text Search (FTS)**, and **vector stores (`pgvector` + hosted stores)**, naive LLM usage fails in four predictable ways:

1. **Multi-turn context bloat (`O(T * C)` token amplification):** Dumping 30 raw files (`~120k` tokens) into turn 1 re-bills those tokens on every subsequent tool turn and crowds out working attention, even inside a 1M-token context window.
2. **Vocabulary collision across incompatible terms:** Vector similarity ranks an open obligation (`OWE-51`), a conditional result (`DER-9128` holding on `f4_real_gibbs_weight_terms`), a host-only theorem (`DER-9123`), and an unverified historical draft (`atlas/papers/`) side-by-side because they share 95% of their words.
3. **Archive status bleed:** Files under `atlas/papers/` and `dag/derivations/tfqm/` retain historical source wording (including "proved" or "verified" in earlier drafts). Treating prose chunks as live status corrupts downstream reasoning.
4. **Index-vs-worktree code drift:** Copies of `.lean` and `.rs` files in `retrieval_chunks` or vector stores are pinned to `snapshot_revision`; editing from cached index text without checking the live Git blob introduces stale imports and broken theorem signatures.

This guide defines the exact division of labor across storage surfaces and the step-by-step Gemini loops for **(A) closing DAG obligations and proofs**, **(B) digesting `atlas/papers` and external papers once**, and **(C) turning verified DAG subgraphs into shippable Omega Engine code and market products**.

---

## 2. Division of Labor Across the Four Storage Surfaces

Each storage layer answers one class of question. Query them in order from cheapest/most structured to broadest/most expensive:

```mermaid
flowchart TD
    Q["Task Intake: DAG Obligation, Bug, Paper Question, or Product Feature"] --> S0
    S0["Surface 0: Standing Triage Shelf & Negative Witnesses\nsource_triage_registry.jsonl + research_notes + negative_witnesses"]
    S0 -->|"Known trap or settled source"| Pin["Reuse banked disposition & countermodels"]
    S0 -->|"Needs graph, terms, or status"| S1["Surface 1: Relational Hypergraph + FTS\nLocal PostgreSQL omega_memory.*"]
    S1 -->|"Filter by snapshot, status, MSC/PhySH subject, holds_on"| Packet["Bounded EvidencePacket (2,500-4,000 est. tokens)"]
    Packet -->|"Cross-terminology gap"| S2["Surface 2: Semantic Vector Search\npgvector RRF + hosted vector_stores.search"]
    S2 -->|"Candidate file_id or chunk_id"| S3["Surface 3: Exact Source Span & Host Compilers\nfetch-source (commit + line_span) -> Rust probe -> Lean 4.33.0"]
    Packet -->|"Exact file & line_span known"| S3
    S3 -->|"Pass + Receipt"| Bank["Update DAG/code, sync committed DAG, bank triage/witnesses"]
    S3 -->|"Refuted by probe"| Neg["Record countermodel: & obstructs: on active card"]
```

| Surface | Backing Store | Authoritative Over | Never Use For | Typical Cost |
| --- | --- | --- | --- | --- |
| **0. Standing Shelf & Negative Witnesses** | `omega_engine_applications/omega_codex_apps/codex_search/state/source_triage_registry.jsonl`, `omega_memory.research_notes`, `ResultCard.negative_witnesses` | Already-vetted paper verdicts (`PROMOTE_TO_SLICE`, `DEFECT_NOTE`), known subscript slips, and `countermodel:` / `obstructs:` boundaries | Discovering unseen files | `0` LLM tokens (`<10 ms`) |
| **1. Relational Hypergraph + FTS** | Local PostgreSQL `omega_memory.*`; SQLite is an explicit offline cache | Snapshot-pinned `effective_status`, `holds_on` / `term_versions`, conjunctive `inference_steps` (`step_premises`), `MSC2020`/`PhySH`/`PhilPapers` subjects, `Q1`–`Q4` work queues, exact identifier/theorem/slug lookup | Substituting for a compiler check | `0` LLM tokens (`<50 ms`) |
| **2. Semantic Vector Stores** | PostgreSQL `pgvector` (`vector(384)` on `claim_versions` + `retrieval_chunks`) & hosted stores (`anomalon_vec_store_001`/`002`, Gemini Context Cache for long PDFs) | Cross-vocabulary discovery across `atlas/papers/`, `C:\.ana\library`, `lean4/`, and `code/rust/` when exact symbols or MSC codes are unknown | Deciding whether a claim is `ESTABLISHED` vs `OPEN`, or filtering without a snapshot/edition guard | `0` generation tokens for search (`embedding_text_sha256` cache reuses unchanged chunks) |
| **3. Pinned Git Blobs & Host Verifiers** | `fetch-source` / Git worktree + `lake build`, `check_primitive_difference`, `cargo test --offline`, `gated_execution`, `omega_symbol_game` | Exact source lines for editing, Lean 4 type/axiom checking (`propext`, `Quot.sound`), and exact-rational Rust execution receipts | Broad exploratory search across 30,000 files | Host CPU only |

---

## 3. Core Operating Rules for Gemini Sessions

### Rule 1: Keep the Main Coordinator Context Lean (`2,500–4,000` Token Packet First)

- Begin every derivation, code repair, or product-extraction task by pulling a **bounded `EvidencePacket`** (`token_budget` between `2,500` and `4,000` estimated tokens) rather than reading full dossiers or ledgers into the main conversation.
- Read the packet's `holds_on` definitions (`included_term_definitions`), `evidence_state`, `subject_taxonomy`, `negative_witnesses`, and `missing_evidence_warnings` together before planning edits.
- Then call `fetch-source` (or `read_file` in the active worktree after checking `snapshot_revision`) **only** on the specific `line_span`s you need to inspect or edit.

### Rule 2: Delegate Long Archive/Paper Reads to Isolated Subagents or Cached Contexts

- When a task requires reading a 30–80 page monograph in `atlas/papers/` or multiple external papers from `C:\.ana\library`, **do not** load raw full-text documents into the primary coding conversation.
- In Antigravity / multi-agent Gemini setups, dispatch a read-only `research` subagent (or a single cached-context Gemini call when running via API) with a strict extraction schema:
  - Exact equation/lemma text and source `line_span` / section,
  - Explicit assumptions (`Terms`) required by the source,
  - Known notation mismatches relative to `omega_codex`,
  - A concrete finite test case (`n <= 4`) that can falsify the claim in Rust or Lean.
- Only the compact structured summary (`<1,000` tokens) enters the main coordinator context, and the source disposition is immediately banked to `source_triage_registry.jsonl` (`triage add`) or `omega_memory.research_notes`.

### Rule 3: Query Relational Guards *Before* Semantic Ranking

- Whenever PostgreSQL (`omega_memory`) is available, filter on structured columns **inside** the query before ranking by BM25 or cosine distance:
  - `claim_version = resolved_snapshot` (never mix historical snapshots in unversioned queries),
  - `edition = 'active_codex'` and `role != 'generated_index'` (exclude `tfqm_pinned`, `archive_snapshot`, `recovered_source`, and `CLAIM_LEDGER.md` boilerplate unless `--include-historical` is intentional),
  - `subject_filter` via `omega_memory.hybrid_search_claims_filtered(...)` or `--subject <MSC_OR_KEY>` so high-frequency words (`witness`, `quotient`, `kernel`, `trace`) in unrelated mathematical areas cannot crowd out target-domain claims.

### Rule 4: Probe Before Proving (`woland-unverified-source-claim-fails-host-check`)

- Before spending turns constructing a Lean 4 proof or porting an algorithm into `omega_engine`, write and execute a small deterministic Rust probe (exact `num-rational` / integer arithmetic) or finite Lean check (`decide` / `#eval` on a declared finite carrier) covering degenerate cases (`0`, `1`, `2` elements, identity maps, non-transitive group actions, disconnected graphs).
- If the probe finds a counterexample, **stop formalizing the false statement**: record `countermodel: ...` and `obstructs: ...` directly in the active claim dossier so future sessions inherit the obstruction automatically.

### Rule 5: Treat Indexed `.lean` and `.rs` Chunks as a Cross-Estate Symbol Map, Not Working Files

- Indexing `lean4/` and `code/rust/` in `retrieval_chunks` (with `source_category = 'lean_rust_python_source'`) solves a major bottleneck: finding existing helper lemmas, type definitions, and Rust check harnesses across `958+` Lean modules and `10` check crates without slow full-tree regex scans.
- Once FTS or `pgvector` identifies `lean4/WitnessedDifference/...` or `code/rust/src/...`, always read the current file from the active Git worktree before editing, and check `git log -n 1 -- <path>` if `snapshot_revision` lags `HEAD`.

---

## 4. Playbook A: Moving Faster on DAG & Mechanization Slices (`Q1` -> `Q4`)

### Step 1: Select a Disjoint Slice by Queue and Subject

Use `work-queue` locally (or query `omega_memory.claim_versions` in PostgreSQL) scoped to one subject area so related definitions and Lean imports stay hot in cache:

```powershell
# Local PostgreSQL DAG CLI (shared Studio connection settings)
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py work-queue --limit 0
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py work-queue --queue Q3 --subject 68Q45 --limit 10
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py work-queue --queue Q4 --subject 68Q45 --limit 10
```

Equivalent PostgreSQL query for a Gemini tool or MCP database adapter:

```sql
-- Pull open or evidence-gap claims in one controlled subject (e.g., MSC2020 68Q45) on the latest snapshot
WITH latest AS (
    SELECT snapshot_revision AS ver
    FROM omega_memory.snapshots
    WHERE is_published = TRUE
    ORDER BY created_at DESC, snapshot_seq DESC, snapshot_revision DESC
    LIMIT 1
)
SELECT
    cv.claim_id,
    cv.effective_status,
    cv.primary_subject_code,
    cv.descriptive_slug,
    cv.holds_on,
    cv.verification_types,
    cv.evidence_state->>'gated_execution_summary' AS gated_status
FROM omega_memory.claim_versions cv
JOIN latest l ON cv.claim_version = l.ver
WHERE cv.primary_subject_code LIKE '68Q%'
  AND (
      cv.effective_status IN ('OPEN', 'PRICED_OPEN')
      OR (cv.bucket = 'DERIVED' AND NOT (cv.verification_types @> ARRAY['formally_checked', 'numerically_tested']))
  )
ORDER BY cv.effective_status, cv.claim_id
LIMIT 20;
```

### Step 2: Pull the Term Cluster and Bounded Packet

Choose neighboring claims that share the exact same `holds_on` terms (`depth` 1 or 2) so one Lean module or Rust test suite can close an entire compatible cluster without mixing incompatible assumptions:

```powershell
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py get-dependencies DER-52 --depth 2 --term-cluster
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py build-packet "OWE-51 DER-52" --token-budget 3000
```

### Step 3: Search Indexed Lean & Rust Code for Reusable Infrastructure

Before writing new definitions from scratch, query both lexical FTS and hybrid RRF for existing structures on the same terms:

```powershell
# Local lexical + subject-filtered search
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py search "quotient fiber decoder" --subject 68Q45 --limit 6
```

```sql
-- PostgreSQL subject-scoped hybrid RRF search (lexical FTS + 384-d pgvector cosine similarity)
SELECT *
FROM omega_memory.hybrid_search_claims_filtered(
    query_text => 'behavioral quotient readout equivalence',
    query_embedding => $1::vector(384),
    target_version => NULL,
    subject_filter => '68Q45',
    match_count => 8,
    rrf_k => 60
);

-- Locate indexed Lean 4 and Rust source chunks citing or implementing those claims
SELECT chunk_id, source_path, line_start, line_end, asserted_claims
FROM omega_memory.retrieval_chunks
WHERE snapshot_revision = (
    SELECT snapshot_revision FROM omega_memory.snapshots
    WHERE is_published = TRUE
    ORDER BY created_at DESC, snapshot_seq DESC, snapshot_revision DESC LIMIT 1
)
  AND source_category = 'lean_rust_python_source'
  AND fts_doc @@ websearch_to_tsquery('english', 'Quotient BehavioralQuotient')
LIMIT 10;
```

### Step 4: Execute Scoped Host Checks, Record Receipts, and Sync Only the Delta

1. Check for active `lake`, `lean`, `cargo`, or `rustc` processes across worktrees before starting a heavy build; run targeted checks (`lake build <Module>`, `cargo test --offline --manifest-path code/rust/Cargo.toml -p <crate> --test <test>`).
2. Verify axiom dependencies (`propext` and `Quot.sound` ceiling where applicable) via `check_primitive_difference --module <Module> --verify-receipt`.
3. Update the five-field active dossier heading and check formatting with `omega_memory.py check-card <ID> <PATH>`.
4. After committing, run `omega_memory.py sync-dag --revision HEAD` to stream the committed DAG directly into local PostgreSQL. Then run `omega_memory.py embedding-delta --from-snapshot <PREV_SHA>`. The refresh starts no embedding worker. Any later embedding operation should reuse matching text hashes and respect the edition's declared input scope.

---

## 5. Playbook B: Mining `atlas/papers/` and External Literature Without Re-Reading

1. **Check the Standing Shelf first (`0` tokens):**

   ```powershell
   python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py triage list
   ```

   Also check `omega_memory.research_notes` for the target `claim_id` or `source_path`. If a paper or archive chapter already carries `PROMOTE_TO_SLICE`, `CONTEXT_ONLY`, or `DEFECT_NOTE`, reuse that note directly.
2. **Scoped Historical Search (Explicit Opt-In Only):**
   When reconstructing an unported archive result from `atlas/papers/` or `tfqm`, pass `--include-historical` (or query `edition IN ('archive_snapshot', 'tfqm_pinned')` explicitly in PostgreSQL) so historical claims are explicitly labeled as source provenance rather than active DAG theorems:

   ```powershell
   python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py search "meron cluster fermion sign" --include-historical --limit 6
   python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py search --corpus literature --query "meron cluster algorithm fermion sign" --max-results 5
   ```

3. **Subagent Isolation + Primary Fixture Check:**
   Have an isolated `research` subagent read the candidate `file_id` (`vector_store_workflow.py read --file-id ...`) or `atlas/papers/...` file, verify matrix signs/subscripts against primary JSON/PDF fixtures, and return a compact candidate specification.
4. **Bank the Outcome Immediately:**
   Whether the source yields a valid construction or fails a finite Rust probe, record the verdict via `vector_store_workflow.py triage add ...` (and `omega_memory.research_notes` when synced) so no human or agent ever pays tokens to re-discover the same paper defect next month.

---

## 6. Playbook C: Accelerating Anomalon's Omega Engine & Downstream Tech Products

The PostgreSQL hypergraph + code index is not just a math archive—it is a **verified component catalog** for building **Anomalon's Omega Engine** (`omega_engine/crates_rs/`, `omega_engine_pfp` Symbol Game, `omega_engine_operads`, `omega_engine_epistemic_immune_system`, `omega_engine_woland`) and shipping high-assurance software products.

### 6.1 Extracting a Verified Product Module from a DAG Subgraph

When designing or hardening an Omega Engine subsystem (for example, a cochain obstruction solver, a BCNF–5NF relational schema repair engine, a deterministic replay auditor, or an epistemic gate):

1. **Query the Certified Subgraph:**
   Select `ESTABLISHED` claims in PostgreSQL under the target subject (`68P15` relational database theory, `68Q45` automata/replay, `18G35` cochain complexes, `90C` discrete optimization, `03B35` mechanized proof checkers) where `verification_types @> ARRAY['formally_checked', 'numerically_tested']`.
2. **Translate DAG Structure Directly into Clean Architecture Artifacts:**

   | Research Memory Artifact (`omega_memory`) | Omega Engine / Product Engineering Target |
   | --- | --- |
   | `holds_on` + `term_versions` (`Terms`) | **Domain Input Contracts & Preconditions** (`omega_contracts`, Rust newtypes / Python Pydantic v2 boundary validators). Any input violating `holds_on` returns a typed ROP `Err(Refusal)` instead of silently coercing. |
   | `claim_versions.statement` + `lean_theorems` | **Postcondition & Certificate Spec** (`omega_certifiers` / dual witness check, e.g., zero-gap rational certificate or exact L1 obstruction drop $\|\Phi_1\|_{1,\omega}$). |
   | `evidence_links` (`rust_check` / `code/rust/src/...`) | **Reference Exact-Arithmetic Kernel** ready to port or wrap behind a sovereign Rust crate in `omega_engine/crates_rs/` (zero floating-point drift). |
   | `counterexamples` + `negative_witnesses` (`countermodel:` / `obstructs:`) | **Falsifying Regression Suite & OEEIS Antibodies** (`omega_engine_epistemic_immune_system` negative controls ensuring the product rejects known bad inputs in both polarities). |
   | `PRICED_OPEN` / `OPEN` neighbors in `step_premises` | **Explicit Product Non-Claims & Feature Flags** (prevents product docs, UI copy, or agent prompts from promising properties outside the verified carrier). |

3. **Drive Gemini Through the Symbol Game / PFP Boundary at Runtime:**
   In Omega Engine applications and Woland workflows (`omega_engine_pfp`, `omega_engine_woland`):
   - **Retrieval feeds the proposer:** Gemini receives a compact, snapshot-pinned packet of applicable `Terms`, domain contracts, and historical antibodies from PostgreSQL/FTS before proposing a candidate patch, schedule, or mathematical witness.
   - **The Rust host disposes:** Gemini's output carries `AuthorityEffect: None`. The compiled Rust evaluator (`omega_symbol_game` / `omega_certifiers`) checks the candidate against the exact relational contract, computes the discrete L1 residual, and either admits a non-increasing/zero-residual step or returns a structured `Refusal` naming the violated constraint.
   - **Closed-loop Flywheel:** Every novel refusal or production edge case encountered in Omega Engine can be logged as an OEEIS antibody and, when it exposes a genuine mathematical boundary, registered back into `omega_codex` as a priced `OWE-*` obligation or `countermodel:` witness.

4. **Respect Repository-Specific Licensing & Clean Packaging Boundaries:**
   Cite and check each repository's governing license files separately before moving code or prose into downstream packages:
   - **`omega_codex`:** Root [LICENSE](../../../LICENSE) is **Apache License 2.0**, while imported Anomalon subtrees inside this checkout carry their own source licenses (for example, [omega_engine_applications/omega_codex_apps/codex_papers/LICENSE](../codex_papers/LICENSE) and [.agents/LICENSE](../../../.agents/LICENSE) under `PolyForm-Noncommercial-1.0.0`, plus source-specific provenance and per-package `LICENSE` files recorded under `atlas/PROVENANCE.json` and `atlas/papers/`).
   - **`anomalon` (Omega Engine):** Root `LICENSE` and `LICENSING.md` govern repository code under **`PolyForm-Noncommercial-1.0.0`** and paper prose/figures under **`CC BY 4.0`** (with per-package exceptions documented in `anomalon/LICENSING.md`).
   Keep Apache-2.0 components, `PolyForm-Noncommercial-1.0.0` subtrees, and separately author-licensed commercial deliverables distinct during product packaging.

---

## 7. Incremental Sync & Hosted PostgreSQL Preflight Checklist

Before enabling or updating hosted Supabase / PostgreSQL synchronization from a newly merged `main` commit:

1. **Run the PostgreSQL Upgrade & Repeat-Application Preflight Locally (`0` cloud risk):**

   ```powershell
   uv run --offline --python 3.12 --with pgserver --with "psycopg[binary]" `
     python omega_engine_applications/omega_codex_apps/codex_search/atlas/verify_postgres_schema_migration.py --ephemeral
   ```

   This spins up an ephemeral PostgreSQL 16 + `pgvector` server, loads the pre-taxonomy schema (`269e72a22`), populates multi-snapshot rows and embeddings, upgrades via `supabase_research_memory_schema.sql`, verifies `fts_doc`, `snapshot_seq`, `hybrid_search_claims_filtered`, and non-superuser RLS (`anon` / `authenticated` / `service_role`), re-applies the schema a second time to check zero index/column churn, and runs four negative-control schema mutations. When running `--postgres-uri` against a hosted staging server, confirm `"role_attributes_verified_non_bypass": true` alongside `"status": "PASS"` in the JSON receipt so the RLS check reflects non-superuser, non-`BYPASSRLS` roles.

2. **Refresh the Committed DAG & Inspect Changed Embedding Hashes:**

   ```powershell
   python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py sync-dag --revision HEAD
   python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py embedding-delta --from-snapshot <PREV_SHA> --limit 50
   ```

   (`--revision` on the direct refresh resolves Git refs such as `HEAD`; `--from-snapshot` and optional `--snapshot` on `omega_memory.py` take indexed 4–40 character hex commit prefixes, defaulting `--snapshot` to the latest indexed snapshot.)
   Reuse cached 384-d vectors for every `reused` `embedding_text_sha256` (`92%+` across typical commits), compute embeddings only for `new` digests, and load the new snapshot transactionally using `service_role` credentials stored strictly in environment variables (never committed).

---

## 8. Scope and Claim Discipline Summary

1. **What this workflow supports:** Token-bounded retrieval (`2,500–4,000` estimated-token packets), snapshot-pinned separation of `active_codex` claims from `atlas/papers/` historical text, pre-`LIMIT` controlled-subject filtering in both SQLite FTS5 and PostgreSQL `pgvector` RRF (`hybrid_search_claims_filtered`), incremental embedding reuse via `embedding_text_sha256`, and deterministic mapping from verified DAG subgraphs (`holds_on`, `lean_theorems`, `rust_checks`, `negative_witnesses`) to Omega Engine contracts, kernels, and negative-control tests.
2. **What this workflow does not support:** Treating PostgreSQL rows, FTS matches, vector search hits, or Gemini syntheses as proof certificates (`AuthorityEffect: None`), bypassing `lake build` / `cargo test --offline` / `omega_symbol_game` host verification, or overriding repository-specific and source-specific license terms (`omega_codex/LICENSE` Apache-2.0 vs `PolyForm-Noncommercial-1.0.0` imported/Anomalon packages).
3. **Narrowest defensible claim:** Combining snapshot-pinned relational/FTS filtering (`omega_memory`) with `embedding_text_sha256`-deduplicated vector search, isolated subagent archive reading, and mandatory pre-formalization Rust/Lean host probes bounds per-slice prompt context while preserving exact `Terms`, countermodels, and receipt provenance across `omega_codex` and `anomalon`.
4. **Next test needed:** Measure end-to-end token consumption and wall-clock time on one live Gemini derivation slice (`Q3`/`Q4`) and one Omega Engine crate extraction using `build-packet` + `hybrid_search_claims_filtered` against a populated PostgreSQL 16 + `pgvector` instance synced from `16be51860`.
