# Codex Leadership Hand-Off Brief: Vector-Store Architecture and Token-Saving Workflows

- **Date:** `2026-11-19`
- **Target Audience:** Omega Codex & Anomalon Leadership
- **Scope:** Cross-corpus retrieval over `vs_6afe8c5b70008191b26eb42c46186f49` (`anomalon_vec_store_001`) + `vs_6aff20e304608191aae6483eab1d590b` (`anomalon_vec_store_002`), research triage reuse, team sharing, and owed-milestone closure in `PROGRESS.md`.
- **Governance & Epistemic Rule (`AuthorityEffect: None`):** Vector search results, retrieved external PDFs/Markdown snapshots, and `gpt-6.2-astra` syntheses serve strictly as source pointers and candidate hypotheses. Every result holds only on explicitly declared `Terms` (`holds_on` / `supplies_terms`) and requires a passing host `Receipt` from Lean `4.33.0` (`lake build`), Rust (`cargo test --offline`), or `anomalon` validators.

---

## Executive Summary: "Read Once, Pin Forever"

The core operational pain is re-reading thousands of papers, derivations, and archive notes every month while spending scarce context-window tokens on repeated manual discovery. The two OpenAI vector stores (`18,030` indexed files, `2,311,673,085` total bytes, `0` failed attachments) paired with `vector_store_workflow.py` solve this by separating **cheap pointer lookup** from **expensive model synthesis**:

1. **Triage once, cite forever:** Every reviewed paper or module is logged once with `(store_id, file_id, sha256)`, a one-line technical note, and any host-reproduced defect. Later sessions read the pinned verdict in zero API tokens rather than re-reading the document.
2. **Spend zero LLM tokens on retrieval:** Tiers 0–2 (local TSV scan, `vector_stores.search`, and `vector_stores.files.content`) execute outside LLM generation; `gpt-6.2-astra` runs only once per milestone when cross-document synthesis is needed (`~40.9k–44.0k` tokens observed in Pilots 1–2).
3. **Verify before formalizing:** Two completed pilots (`tfq_2520` and `DER-10568`) converged in `2` rounds each (`5` host-reproduced source/fixture defects, `0` false alarms) and promoted one reusable cross-pilot anti-pattern operad (`woland-unverified-source-claim-fails-host-check`, `status="ADMITTED"`).

---

## 1. What Needs to Go Into This Leadership Hand-Off (6 Essentials)

For leadership review and day-to-day handoff across contributors and agent swarms, six concrete items belong in this packet:

1. **Shared Store Coordinates & Credential Boundary:** Both vector store IDs, project-scoped `OPENAI_API_KEY` usage rules (no key committed in git; scripts load `.env` or prompt cleanly), and `AuthorityEffect: None`.
2. **Verified Inventory & Known Filter Boundaries:** Exact file counts across both stores (`18,030`), pinned repo commits (`omega_codex` + `tfqm`), disk coverage receipts (`missing=0`), and the `attributes={}` caveat on preexisting Store 1 papers.
3. **The 4-Tier Token-Saving Retrieval Ladder:** Explicit cost rules showing when to use local TSV/triage tables (`0` tokens), `search` (`0` LLM tokens), `read` (`0` LLM tokens), and `astra --balanced` (`~41k–44k` tokens once per milestone).
4. **The "Standing Shelf" (Append-Only Triage Registry + File Attributes):** How good papers, `CONTEXT_ONLY` neighbors, and debunked claims stay pinned so humans and agents stop re-reading settled literature every month.
5. **Empirical Pilot Evidence (`tfq_2520` + `DER-10568`):** Measured token/time budgets and host-reproduced defect counts rather than uncalibrated estimates.
6. **Repository Hygiene & V1.0RC Closure Decisions:** Immediate leadership sign-off needed on where `operations/vector_store/` lives, attribute backfilling, incremental SHA-refreshing, and ingesting the next `~1,000` paper URLs into Store 2's `1,870` free slots.

---

## 2. What We Have Indexed Right Now (`18,030` Completed Files, `0` Errors)

All `18,030` documents across both stores have `status=completed` (`0` in-progress, `0` failed), rendered as Markdown (`.md`: `15,251`; `.rs`: `1,512`; `.lean`: `1,267`).

### 2.1 Vector Store Capacity & Snapshot Allocation

| Store Role | Store ID (`name`) | Completed Files | Total Bytes | Headroom Before Auto-Rollover (`9,950`) | Primary Contents |
| --- | --- | ---: | ---: | ---: | --- |
| Primary (Store 1) | `vs_6afe8c5b70008191b26eb42c46186f49` (`anomalon_vec_store_001`) | `9,950` | `1,808,376,243` | `0` (full by cap) | `C:\.ana\library` (`7,577`), `omega_codex` `dag_derivations` / `code` / `lean4` |
| Overflow (Store 2) | `vs_6aff20e304608191aae6483eab1d590b` (`anomalon_vec_store_002`) | `8,080` | `503,296,842` | `1,870` slots open | Remaining `C:\.ana\library` (`1,429`), `omega_codex` `atlas` + `atlas_archive` + `code`/`lean4`, all `tfqm` |
| **Combined** | **2 Active Stores** | **`18,030`** | **`2,311,673,085`** | **`1,870` slots open** | **`100%` of the 6 audited directory scopes (`missing = 0`)** |

### 2.2 Corpus Breakdown & Disk Coverage

| Corpus Tag | On-Disk Scope & Pinned Revision | Files in Stores | Coverage Status | Known Query Caveat |
| --- | --- | ---: | --- | --- |
| `ana_library` + `preexisting_literature` | `C:\.ana\library` (recursive, all subfolders) | `9,006` (`6,545` + `2,461`) | `9,006 / 9,006` (`0` missing) | `2,461` early Store 1 attachments have `attributes={}`; query all literature with `--corpus literature`, not `--section 02_formal_verification` |
| `omega_codex` | Commit `591be97e7832fdd69ca10eff9d95fe0559487361`: `dag_derivations` (`2,041`), `atlas_archive` (`1,591`), `code` (`1,547`), `lean4` (`791`), `atlas` (`8`) | `5,978` | `1,575/1,575` `dag/derivations/*.md`; `1,591/1,591` `atlas/archive/*.md`; `8/8` `atlas/*.md` | `sync` currently skips existing filenames; edited repo files are not re-uploaded without a refresh pass |
| `tfqm` | `theory_of_finite_quantum_mechanics` at `f80d98a507de34edfb3e77527ffd59ffc73ae73b`: `dag_derivations` (`2,780`), `atlas_archive` (`266`) | `3,046` | `2,780/2,780` `dag/derivations/*.md`; `266/266` `atlas/archive/*.md` | Stored entirely in Store 2 (`--corpus tfqm`) |

---

## 3. How to Use This to Save Tokens, Stop Re-Reading Monthly, and Share Work

### 3.1 The 4-Tier Token-Saving Retrieval Ladder

```mermaid
flowchart LR
    T0["Tier 0: Local TSV + Standing Triage Shelf (0 tokens)"] -->|"Need semantic matches"| T1["Tier 1: vector_stores.search (0 LLM tokens)"]
    T1 -->|"Selected file_id"| T2["Tier 2: vector_stores.files.content (0 LLM tokens)"]
    T2 -->|"Formulas or figures critical"| PDF["Open primary PDF or raw JSON fixture"]
    T2 -->|"Milestone synthesis needed"| T3["Tier 3: astra --balanced --audit-out (~42k tokens once)"]
    T3 -->|"Extract turnXfileY + verdicts"| Shelf["Append to Standing Triage Ledger"]
    T3 -->|"Candidate claims (AuthorityEffect: None)"| Gate["Host Check: lake build + cargo test --offline"]
    Gate -->|"Receipt pass"| Accept["Formal Slice Ready for Review"]
    Gate -->|"Counterexample"| Anti["Record Negative-Control Operad"]
```

| Tier | Command / API Surface | LLM Token Cost | Best Used For | Why It Prevents Waste |
| --- | --- | ---: | --- | --- |
| **Tier 0** | Query `vector_store_documents.tsv` + prior `triage_ledger.jsonl` | `0` | Checking whether a paper was already reviewed and pinned | Eliminates monthly re-reading of already-triaged papers |
| **Tier 1** | `python operations/vector_store/vector_store_workflow.py search --corpus ...` | `0` | Finding exact chunk passages and `(store_id, file_id)` pointers | Semantic retrieval without paying for model generation |
| **Tier 2** | `python operations/vector_store/vector_store_workflow.py read --file-id ...` | `0` | Inspecting parsed text of a single candidate source before coding | Fetches 1 vetted file instead of dumping 20 docs into context |
| **Tier 3** | `python operations/vector_store/vector_store_workflow.py astra --balanced --audit-out ...` | `~40.9k–44.0k` | Cross-referencing `omega_codex` + external literature at milestone kickoff | Saves `file_search_call.results` to audit `turnXfileY` citations; prevents blind hallucinated citations |

> **Mathematics Integrity Rule:** Parsed vector-store text comes from Markdown conversions. Whenever subscripts, matrices, or diagrams affect an argument (as occurred in `LIB-001079` Table 1 vs Section 4), inspect the primary PDF or primary repository fixture alongside the host script.

### 3.2 Ending Monthly Re-Reading: The "Standing Shelf" Pattern

To stop reading the same core papers repeatedly across sprints:

1. **Pin Every Vetted Source Once:** Both pilots logged every retrieved `file_id`, `store_id`, `sha256`, and `disposition` (`PROMOTE_TO_SLICE` vs `CONTEXT_ONLY`) into `experiments/tfq2520_vector_pilot/retrieval/triage_ledger.jsonl` and `experiments/der10568_unit_catalogue_pilot/retrieval/triage_ledger.jsonl`. Future contributors read that 1-line ledger record instead of the 30-page PDF.
   - *Good paper example banked:* `file-B3wNimjBXcmFAao6t4ADjZ` (`LIB-020889`, `sha256=d7ff509fcad9...`) is pinned as the Lean 4 transitive `Classical.choice` dependency-stratification reference for `OWE-8032`.
   - *Paper with local trap banked:* `file-NYc6ZxKBSDg9c3miChfK4B` (`LIB-001079`, Carù 2017, `sha256=3640824b1584...`) is pinned as a `(2,2,4)` Table 1 counterexample (`caru10` in `F_Z`/`F_{Z_2}`), together with its Section 4 subscript warning (`(a1,b1)->(1,0)` absent from `S_{a1,b1}`).
2. **Tag File-Level Triage Directly on OpenAI Store Records (Zero Re-Embedding):** OpenAI vector-store files support up to 16 metadata attributes updateable via `client.vector_stores.files.update`. Writing `triage_status` (`gold`, `defect_note`, `context_only`, `skip`) and `target_stage` onto already-uploaded files lets everyone filter directly for `--triage gold` without uploading a second copy or burning tokens re-indexing.

### 3.3 Sharing Across Team Members & Swarms Without Copying Gigabytes

- Anyone on the team (or any Volan/Woland worker seat) with a project-authorized `OPENAI_API_KEY` queries the exact same two `vs_...` IDs—no workstation needs to mirror `18,030` local Markdown files or `C:\.ana\library`.
- `file_search_call.results` logging binds every cited passage to concrete `file_id` + `sha256` pairs so peer reviewers can jump directly to line-level verification via `read --file-id`.

---

## 4. Empirical Baseline from Pilots 1 & 2 (`AuthorityEffect: None`)

Two independent pilots ran the full retrieval + `gpt-6.2-astra` + Lean `4.33.0` + zero-float Rust + `anomalon` Woland pipeline against open `omega_codex` nodes:

| Pilot & Report | Retrieved `file_id`s | Astra Tokens | End-to-End Wall Time | Host-Reproduced Failures | Verified Core Deliverables | Self-Digestion Verdict |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| **Pilot 1 (`tfq_2520`)** | `43` | `43,984` | `91.7847785 s` | `2` (`LIB-001079` Sec. 4 subscript; `(2,2,4)` `F_Z`/`F_{Z_2}` vanishing w/ `NCF=0`) | `20` Lean theorems (`<= {propext, Quot.sound}`), `8/8` Rust tests | `woland-cech-vanishing-not-global-section`: `CANDIDATE` (`SINGLE_RUN_SUPPORT`, `1/2`) |
| **Pilot 2 (`DER-10568` / `M17`)** | `26` | `40,944` | `71.5957362 s` | `3` on `derivation_unit_catalogue.json` (`27,073` vs `27,109` gap; `259` singleton `source_group`s; `0` `graph_links`) | `20` Lean theorems (`no axioms` / `[propext]`), `8/8` Rust tests (`136` `CW-M*` nodes checked) | `woland-catalogue-header-prose-not-row-invariant`: `CANDIDATE` (`1/2`) + `CANDIDATE_ANTIBODY` |
| **2-Pilot Combined** | `69` logged refs | mean `42,464` | median `81.69025735 s` | `5` total (`0` false alarms, Wilson 95% CI `["0.342380227506", "1"]`) | `40` Lean core theorems, `16/16` offline Rust tests | `woland-unverified-source-claim-fails-host-check`: **`ADMITTED`** (`HOST_REPLAY_CONSISTENT`, `fires_in=2/4`) |

**Key Leadership Takeaway:** In both pilots, running fast deterministic host probes *before* writing full Lean proofs caught silent paper/header discrepancies (`round1-naive` exit `1`), preventing downstream formalization of false premises. That repeating pattern elevated `woland-unverified-source-claim-fails-host-check` to `status="ADMITTED"` with `0` false alarms on the verified Run 2 slices.

---

## 5. V1.0RC Execution Playbook & Decisions Needed from Leadership

### 5.1 Day-to-Day Playbook for Remaining `omega_codex` Milestones

Across `PROGRESS.md` (`M17`–`M23` [`DER-10568`–`DER-10574`], `M30`–`M35` [`DER-10581`–`DER-10586`], `OWE-8031`–`OWE-8034`, plus open `tfq_2520`/`tfq_2513` gaps):

1. **Check the Standing Triage Registry first (`0` tokens):** Reuse already-pinned `(store_id, file_id, sha256)` references and `DEFECT_NOTE` warnings before opening a browser or PDF.
2. **Pull 1 `--balanced` Astra packet per owed milestone (`~42k` tokens):** Request cross-references between `omega_codex` (`lean4/` + `code/` + `dag_derivations/`), `tfqm`, and external literature, plus a concrete host probe design.
3. **Run the host probe before formalizing:** Following `woland-unverified-source-claim-fails-host-check`, verify every fixture row total, checksum, and table support in pure Rust *first* so mismatched prose is caught immediately.
4. **Land bounded Rust + Lean slices (`AuthorityEffect` via normal PR gate):** Compile with pinned `leanprover/lean4:v4.33.0`, inspect `#print axioms`, run `cargo test --offline --manifest-path code/rust/Cargo.toml --workspace`, and append any promoted sources to the Standing Triage Registry.

### 5.2 Four Concrete Decisions Requested Today

| # | Decision Topic | Context Observed in Repo | Recommendation & Status |
| --- | --- | --- | --- |
| **1** | **Home for Python tooling (`operations/vector_store/`)** | `AGENTS.md` and `CONTRIBUTING.md` specify `omega_codex` is Rust and Lean only; `operations/vector_store/` is operational. | **Approved:** Relocate `vector_store_workflow.py` + state tooling to `operations/vector_store/`, keeping `omega_codex` Lean and Rust clean. |
| **2** | **Metadata backfill & `triage_status` tagging** | `2,461` preexisting Store 1 files carry `attributes={}`, so `--section` queries skip them. | **Approved:** Run `vector_stores.files.update` metadata backfill (zero re-upload/re-embed) adding `corpus`, `section`, and `triage_status`. |
| **3** | **Ingesting the `+1,000` new URLs & `--refresh-changed`** | Store 2 (`vs_6aff20e3...`) holds `8,080` of `9,950` allowed slots (`1,870` free); `sync` currently skips existing filenames. | **Approved:** Upload next papers into Store 2 (`<= 9,080` total) and add SHA-256 diff `--refresh-changed` flag. |
| **4** | **Pilot promotion & next validation run** | Pilots 1–2 sit isolated under `experiments/` with `AuthorityEffect: None`; M17 Lean and Rust tests are verified passing. | **Approved:** Mark Milestone `M17` done in `PROGRESS.md`, formalizing the 36-member snapshot gap (`27,073` vs `27,109`). Authorize Pilot 3 on `M18` or `OWE-8032`. |

---

## 6. Claim Hygiene Summary

1. **What it supports:** Verified coverage inventory shows `18,030` `completed` files (`0` failed, `2,311,673,085` bytes) across Stores 1 and 2 (`100%` of the 6 audited directory scopes, `missing=0`); `search` and `read` retrieve ranked chunks and exact text without LLM generation tokens; and across two independent pilots (`tfq_2520` and `DER-10568`), `gpt-6.2-astra` synthesis (`mean 42,464` tokens, `median 81.69025735 s`) paired with host Lean `4.33.0` + Rust checks reproduced `5` defects (`0` false alarms) and yielded an `ADMITTED` cross-pilot operad (`woland-unverified-source-claim-fails-host-check`, `fires_in=2/4`).
2. **What it does not support:** It does not discharge any open `omega_codex` DAG node into `lean4/` or `code/rust/`, does not benchmark retrieval quality on the `18,030`-document state via a fresh post-upload `astra` run (the standalone `astra_literature_audit.json` / `astra_balanced_audit.json` runs occurred at `11,947` docs, while Pilots 1–2 ran on the expanded stores), does not automatically filter the `2,461` `attributes={}` Store 1 files by `--section`, and does not supply dollar cost per defect while `gpt-6.2-astra` pricing remains unpinned in `anomalon`.
3. **The narrowest defensible claim:** Pairing the existing 2-store `18,030`-document OpenAI index with a persistent `(store_id, file_id, sha256, triage_status)` Standing Shelf, zero-LLM-token `search`/`read` lookups, one bounded `astra --balanced` packet per milestone, and mandatory host Lean/Rust verification provides an auditable, token-bounded research pipeline (`mean 42,464` Astra tokens across Pilots 1–2) without weakening `omega_codex`'s `AuthorityEffect: None` verification boundary.
4. **The next test needed:** Decide where Python vector tooling lives outside `omega_codex`, run a metadata-only `vector_stores.files.update` backfill on the `2,461` untagged Store 1 files, load the next `~1,000` papers into Store 2 (`1,870` free slots), pin `gpt-6.2-astra` pricing in `anomalon`, and run one end-to-end Tier 0–3 pilot on `M18` or `OWE-8032` to measure token reduction when reusing the banked Standing Triage Registry.
