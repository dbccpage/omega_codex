# News Engine Architecture v1 -- Sprint 129 Specification

**Author:** Theorist Agent (Sprint 129 Planning Team, Agent 1/3)
**Date:** 2026-02-07
**Status:** DRAFT -- Pending Validator and Builder review
**Sources:** 8 `.anomalon/` vault documents, 6 Alembic migrations (`alembic_news/`), 4 engine source files

---

## Executive Summary

The News Engine is the Anomalon system's ingestion-to-verdict pipeline for external information. It scrapes web content, extracts structured text, decomposes articles into falsifiable claims, scores each claim for epistemic quality ("bullshit score"), embeds claims into vector space for deduplication and semantic search, maps argumentation structure (premise-conclusion graphs with fallacy detection), and routes high-confidence violations to the Symmetry Breaking Engine (SBE) for Hilbert-space lie detection.

**What exists today (implemented):**
- Five-stage pipeline engines: SeederEngine, ScraperEngine, TextExtractorEngine, ClaimsEngine, EmbeddingEngine
- Six Alembic migrations defining 25+ tables in the `news` schema (PostgreSQL 18)
- Argumentation graph: fallacies, argument links, Walton schemes with critical questions
- Actor normalization: canonical actors, aliases, profiles, document authorship
- pgvector embeddings (1536-dim) on propositions with HNSW index
- NLI-style proposition relations (entailment / contradiction / neutral)
- Proposition clustering with centroid embeddings

**What Sprint 129 must build:**
1. A `NewsEngine` that inherits from `Engine` (ADR-034-001) and orchestrates the full pipeline
2. Source management: `news.sources` and `news.documents` tables (referenced by migrations 003/004 but not yet created -- **OPEN QUESTION**)
3. Integration with the SBE for claim-level symmetry analysis
4. Event Spine telemetry for every pipeline stage
5. RSS/Firecrawl/API ingestion adapters beyond the current URL-seeder

---

## 1. Ingestion Architecture

### 1.1 Sources (Existing + Planned)

| Source Type | Implementation | Status | Crawl Frequency |
|-------------|---------------|--------|-----------------|
| Manual URL seeding | `SeederEngine` reads Markdown URL files | **IMPLEMENTED** | On-demand (CLI: `python -m cli.news_pipeline seed <file>`) |
| API endpoint | `POST /api/news/sources` adds URLs to queue | **IMPLEMENTED** | On-demand |
| RSS feeds | Not implemented | **SPRINT 129** | Every 15 minutes (configurable per feed) |
| Firecrawl web scraping | Not implemented | **SPRINT 129** | Daily for configured domains; real-time for breaking news triggers |
| Twitter/X API | Not implemented | **BACKLOG** | Polling every 5 minutes for tracked accounts/keywords |
| Telegram channels | Not implemented | **BACKLOG** | Webhook-based or polling every 10 minutes |

### 1.2 Existing Pipeline Flow (Verified in Code)

```
SeederEngine              ScraperEngine           TextExtractorEngine
(URLs.md -> queue)        (URL -> HTML)           (HTML -> TEXT1/2/3)
      |                        |                         |
news.site_scrape_urls -> news.raw_scrapes      -> news.text_blobs
  pending -> scraped       pending -> done          pending -> done

ClaimsEngine                          EmbeddingEngine
(TEXT -> claims + scores)             (claims -> vectors)
      |                                     |
news.claims + news.claim_scores   -> news.propositions.embedding
  + news.subclaims                     (1536-dim, HNSW indexed)
```

### 1.3 Pipeline Engine Details

| Engine | File | Input | Output | Concurrency Model |
|--------|------|-------|--------|-------------------|
| `SeederEngine` | `backend/engine_lib/engines/seeder_engine.py` | Markdown file with URLs | `news.site_scrape_urls` rows (UPSERT) | Single-threaded |
| `ScraperEngine` | `backend/engine_lib/engines/scraper_engine.py` | Pending `site_scrape_urls` | `news.raw_scrapes` with raw HTML | aiohttp + per-domain semaphores (2-5 concurrent per domain) |
| `TextExtractorEngine` | `backend/engine_lib/engines/text_extractor_engine.py` | Pending `raw_scrapes` | `news.text_blobs` with TEXT1 (raw), TEXT2 (html-cleaned), TEXT3 (deduped) | trafilatura + newspaper4k dual extraction |
| `ClaimsEngine` | `backend/engine_lib/engines/claims_engine.py` | Pending `text_blobs` | `news.claims`, `news.claim_scores`, `news.subclaims` | Claude 3.5 Sonnet API, batch size 5, `FOR UPDATE SKIP LOCKED` |
| `EmbeddingEngine` | `backend/engine_lib/engines/embedding_engine.py` | Claims/propositions | `news.propositions.embedding` (1536-dim vectors) | OpenAI/Voyage API, pgvector similarity search |

### 1.4 Deduplication Strategy

**URL-level:** `UNIQUE (source_id, url)` constraint on `news.site_scrape_urls` prevents duplicate scrapes of the same URL from the same source.

**Proposition-level:** The `news.propositions` table stores canonical claim text with a `UNIQUE INDEX` on `canonical_text`. Multiple `claim_mentions` from different documents can point to the same proposition. This enables cross-document claim tracking.

**Semantic deduplication:** pgvector HNSW index on `news.propositions.embedding` (cosine distance, m=16, ef_construction=64) enables nearest-neighbor search. Claims within a configurable cosine similarity threshold (e.g., 0.95) should be merged into the same proposition.

**OPEN QUESTION:** The semantic dedup merge logic is not implemented. The HNSW index exists but no engine performs automatic merging. Sprint 129 should implement a `DeduplicationEngine` or add dedup logic to the `ClaimsEngine`.

### 1.5 Sprint 129: New Ingestion Adapters

#### RSS Adapter

```python
class RSSIngestAdapter:
    """Polls RSS feeds and inserts new URLs into the pipeline."""

    async def poll_feed(self, feed_url: str, source_id: int) -> list[str]:
        """
        Fetch RSS XML, extract entry URLs, insert new ones
        into news.site_scrape_urls with source_id.
        Returns list of newly inserted URLs.
        Dedup: skip URLs already in site_scrape_urls for this source_id.
        """
```

**Dependencies:** `feedparser` (Python RSS parser). No LLM required (Tier 0).

#### Firecrawl Adapter

```python
class FirecrawlIngestAdapter:
    """Uses Firecrawl API for JavaScript-rendered page scraping."""

    async def crawl_domain(self, domain: str, max_pages: int = 100) -> list[str]:
        """
        Crawl a domain using Firecrawl's /v1/crawl endpoint.
        Returns list of scraped URLs inserted into pipeline.
        """
```

**Dependencies:** Firecrawl API key. Replaces aiohttp for JS-heavy sites. Falls back to `ScraperEngine` (aiohttp) for static HTML.

**OPEN QUESTION:** Firecrawl pricing model. The EFF calculation should account for per-page Firecrawl costs when deciding whether to scrape a domain.

---

## 2. Data Model

### 2.1 Existing Tables (from 6 Alembic Migrations)

The `news` schema in the `news` database currently contains the following tables, verified from migrations `001` through `006`:

#### Core Pipeline (Migration 001)

| Table | Purpose | Key Columns | State Machine |
|-------|---------|-------------|---------------|
| `site_scrape_urls` | URL job queue | `id`, `source_id`, `code`, `url`, `status`, `retry_count` | `pending -> scraping -> scraped \| error` |
| `raw_scrapes` | Raw HTML storage | `id`, `site_scrape_url_id` (FK), `scraped` (HTML text), `status`, `scrape_engine_version`, `meta` (JSONB) | `pending -> processing -> done \| error` |
| `text_blobs` | Extracted text | `id`, `site_scrape_url_id` (FK), `text1_raw`, `text2_html`, `text3_dedup`, `tags` (JSONB), `kvp` (JSONB), `extraction_method`, `extraction_version` | `pending -> processing -> done \| error` |
| `claims` | Extracted claims | `id`, `site_scrape_url_id` (FK), `claim_text`, `claim_index`, `claim_type`, `source_role`, `speaker`, `evidence_fragments` (JSONB), `llm_model`, `prompt_version` | -- |
| `claim_scores` | Bullshit scores | `id`, `claim_id` (FK), `bullshit_score` (0.0-1.0), `component_scores` (JSONB), `evidence` (JSONB), `score_explanation`, `extraction_run_id` (FK) | -- |
| `subclaims` | Decomposed claims | `id`, `claim_id` (FK), `subclaim_type`, `subclaim_text`, `subclaim_index`, `ambiguity_flags` (JSONB), `verification_category` (TEXT[]), `justification` | -- |

#### Argumentation Foundation (Migration 002)

| Table | Purpose | Key Columns |
|-------|---------|-------------|
| `fallacies` | Logical fallacy dictionary | `fallacy_id`, `name` (UNIQUE), `description`, `example`. Seeded with 15 fallacies. |
| `extraction_runs` | LLM provenance tracking | `id`, `site_scrape_url_id` (FK), `text_blob_id` (FK), `pipeline_name`, `pipeline_version`, `llm_model`, `prompt_version`, `parameters` (JSONB), `status` |
| `propositions` | Canonical deduplicated claims | `id`, `canonical_text` (UNIQUE), `normalized_text`, `embedding` (vector(1536), HNSW indexed) |
| `claim_mentions` | Atomic claims with text spans | `id`, `site_scrape_url_id`, `extraction_run_id`, `text_blob_id`, `proposition_id` (FK), `claim_text`, `claim_index`, `span_start`, `span_end`, `source_role`, `speaker`, `speaker_actor_id` (FK), `speech_act_id` (FK) |
| `claim_components` | Compound claim decomposition | `id`, `parent_claim_mention_id` (FK), `child_claim_mention_id` (FK), `component_type`, `component_index` |
| `argument_links` | Premise-conclusion edges | `id`, `site_scrape_url_id`, `extraction_run_id`, `premise_claim_mention_id` (FK), `conclusion_claim_mention_id` (FK), `link_type`, `warrant_text`, `confidence` (0-1) |
| `argument_link_fallacies` | Fallacy detection join | `argument_link_id` (FK), `fallacy_id` (FK), `confidence` (0-1), `notes` |

#### Actor Normalization (Migration 003)

| Table | Purpose | Key Columns |
|-------|---------|-------------|
| `actors` | Canonical actor entities | `actor_id` (UUID), `actor_type`, `canonical_name`, `country`, `wikidata_id` |
| `actor_aliases` | Surface form mappings | `actor_alias_id` (UUID), `actor_id` (FK), `alias_text`, `alias_norm`, `language` |
| `document_authors` | Document authorship | `document_id` (FK), `actor_id` (FK), `author_order`, `author_role`, `byline_text` |
| `document_scores` | Versioned document BS scores | `document_score_id` (UUID), `document_id` (FK), `score_type`, `score_value` (0-1), `component_scores` (JSONB), `llm_model` |
| `actor_scores` | Versioned actor BS scores | `actor_score_id` (UUID), `actor_id` (FK), `score_type`, `score_value` (0-1), `score_window`, `article_count` |
| `source_scores` | Versioned source calibration | `source_score_id` (UUID), `source_id` (FK), `score_type`, `score_value` (0-1) |
| `actor_source_affiliations` | Actor-outlet relationships | `actor_id` (FK), `source_id` (FK), `affiliation_role`, `start_date`, `end_date` |

#### Quotes & Speech Acts (Migration 004)

| Table | Purpose | Key Columns |
|-------|---------|-------------|
| `speech_acts` | Searle taxonomy dictionary | `id`, `code`, `name`, `category`. Seeded with 23 speech acts across 5 categories. |
| `quote_mentions` | Direct/indirect quotations | `id` (UUID), `document_id` (FK), `speaker_actor_id` (FK), `quote_text`, `char_start`, `char_end`, `quote_type` (direct/indirect/paraphrase), `confidence` |
| `quote_claim_links` | Quote-to-claim links | `quote_id` (FK), `claim_mention_id` (FK), `relation_type` (supports/refutes/illustrates), `confidence` |
| `document_actor_mentions` | Actor mentions in docs | `id` (UUID), `document_id` (FK), `actor_id` (FK), `mention_text`, `char_start`, `char_end`, `mention_type` (named/pronominal/descriptive) |
| `actor_profiles` | Extended actor info | `actor_id` (FK PK), `bio`, `image_url`, `wikipedia_url`, `twitter_handle` |

#### Cross-Document Relations (Migration 005)

| Table | Purpose | Key Columns |
|-------|---------|-------------|
| `proposition_relations` | NLI-style relations | `id`, `source_proposition_id` (FK), `target_proposition_id` (FK), `relation_type` (entailment/contradiction/neutral), `confidence` (0-1) |
| `claim_mention_relations` | Provenance tracking | `id`, `proposition_relation_id` (FK), `source_claim_mention_id` (FK), `target_claim_mention_id` (FK) |

#### Argumentation Schemes (Migration 006)

| Table | Purpose | Key Columns |
|-------|---------|-------------|
| `argument_schemes` | Walton schemes dictionary | `id`, `scheme_name` (UNIQUE), `description`, `scheme_type`. Seeded with 8 schemes. |
| `scheme_critical_questions` | CQs per scheme | `id`, `scheme_id` (FK), `question_text`, `question_order`. Seeded with 28 CQs. |
| `scheme_instances` | Links argument_links to schemes | `id`, `argument_link_id` (FK), `scheme_id` (FK), `confidence` |
| `scheme_cq_evaluations` | CQ evaluation results | `id`, `scheme_instance_id` (FK), `critical_question_id` (FK), `evaluation` (satisfied/failed/unknown), `rationale` |
| `argument_assessments` | Argument quality scores | `id`, `argument_link_id` (FK), `assessment_type` (strength/validity/relevance/sufficiency), `assessment_value` (0-1) |
| `proposition_clusters` | Semantic clustering | `id`, `cluster_name`, `centroid_embedding` (vector(1536)) |
| `proposition_cluster_members` | Cluster membership | `cluster_id` (FK), `proposition_id` (FK), `distance_to_centroid` |

### 2.2 Missing Tables (Referenced but Not Yet Created)

Migrations 003 and 004 reference `news.documents` and `news.sources` tables via foreign keys, but **no migration creates these tables**. This is a **BLOCKING DEPENDENCY** for Sprint 129.

#### Required: `news.sources` Table

```sql
CREATE TABLE news.sources (
    source_id UUID PRIMARY KEY DEFAULT gen_random_uuid(),
    name TEXT NOT NULL,
    code TEXT NOT NULL UNIQUE,            -- Short identifier (e.g., 'cnn', 'bbc')
    url TEXT NOT NULL,                     -- Base domain URL
    source_type TEXT NOT NULL DEFAULT 'web'
        CHECK (source_type IN ('web', 'rss', 'api', 'telegram', 'twitter')),
    tier TEXT NOT NULL DEFAULT 'unrated'
        CHECK (tier IN ('tier_1', 'tier_2', 'tier_3', 'adversarial', 'unrated')),
    calibration_score NUMERIC(5,4),        -- Historical accuracy (0-1)
    contradiction_rate NUMERIC(5,4),       -- Rate of self-contradictions
    is_adversarial BOOLEAN NOT NULL DEFAULT FALSE,
    country VARCHAR(3),
    language VARCHAR(10) DEFAULT 'en',
    rss_feed_url TEXT,                     -- For RSS source type
    crawl_frequency_minutes INT DEFAULT 60,
    last_crawled_at TIMESTAMPTZ,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    updated_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);
```

#### Required: `news.documents` Table

```sql
CREATE TABLE news.documents (
    document_id UUID PRIMARY KEY DEFAULT gen_random_uuid(),
    source_id UUID NOT NULL
        REFERENCES news.sources(source_id) ON DELETE RESTRICT,
    site_scrape_url_id BIGINT
        REFERENCES news.site_scrape_urls(id) ON DELETE SET NULL,

    url TEXT NOT NULL,
    title TEXT,
    byline TEXT,
    published_at TIMESTAMPTZ,
    ingested_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    language VARCHAR(10) DEFAULT 'en',

    tags JSONB,                            -- Topic tags
    content_hash VARCHAR(64),              -- SHA-256 of text3_dedup for dedup
    word_count INT,

    -- H/F/D drive scores (from cognitive warfare analysis)
    drive_h NUMERIC(5,4),                  -- Hunger drive weight
    drive_f NUMERIC(5,4),                  -- Fear drive weight
    drive_d NUMERIC(5,4),                  -- Desire drive weight

    -- SBE integration columns (Sprint 129)
    sbe_magic_gap NUMERIC(8,6),            -- Magic Gap score from SBE
    sbe_stabilizer_entropy NUMERIC(8,6),   -- Shannon entropy of claim vectors
    sbe_coherence NUMERIC(5,4),            -- Coherence (0-1)
    sbe_phase_angle NUMERIC(8,6),          -- Phase angle in Hilbert space
    sbe_verdict TEXT                        -- allow / challenge / block
        CHECK (sbe_verdict IS NULL OR sbe_verdict IN ('allow', 'challenge', 'block')),
    sbe_assessed_at TIMESTAMPTZ,

    provenance_hash VARCHAR(64),           -- Hash of ingestion chain

    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    updated_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),

    CONSTRAINT uq_documents_url UNIQUE (url)
);
```

### 2.3 Entity Relationship Overview

```
news.sources (1) --< news.documents (1) --< news.claim_mentions (N)
                                    |              |
                                    |              v
                                    |      news.propositions (N, deduped)
                                    |              |
                                    |              +-- news.proposition_relations (N:N)
                                    |              +-- news.proposition_clusters (N:N)
                                    |              +-- embedding (vector 1536)
                                    |
                              news.site_scrape_urls (1)
                                    |
                              news.raw_scrapes (1)
                                    |
                              news.text_blobs (1)
                                    |
                              news.claims (N) --< news.claim_scores (N)
                                    |
                              news.subclaims (N)

news.actors (1) --< news.actor_aliases (N)
              |--< news.document_authors (N:N with documents)
              |--< news.actor_scores (N)
              |--< news.actor_source_affiliations (N:N with sources)

news.argument_links (N) --< news.argument_link_fallacies (N:N with fallacies)
                       |--< news.scheme_instances (N) --< news.scheme_cq_evaluations (N)
                       |--< news.argument_assessments (N)
```

---

## 3. Lie Detection Pipeline

### 3.1 Pipeline Overview

```
ARTICLE INGESTION
      |
      v
[1] SCRAPE + EXTRACT (ScraperEngine + TextExtractorEngine)
      |  HTML -> TEXT1/TEXT2/TEXT3
      v
[2] CLAIM EXTRACTION (ClaimsEngine via Claude 3.5 Sonnet)
      |  TEXT2 -> claims[] with types, speakers, evidence
      v
[3] BULLSHIT SCORING (ClaimsEngine, same pass)
      |  claim -> bullshit_score (0.0-1.0) with component breakdown
      |  Components: vagueness, authority_appeal, emotional_manipulation,
      |              jargon_overload, unfalsifiable
      v
[4] SUBCLAIM DECOMPOSITION (ClaimsEngine, per claim)
      |  claim -> subclaims[] (atomic falsifiable units)
      v
[5] EMBEDDING (EmbeddingEngine)
      |  proposition -> vector(1536) via OpenAI text-embedding-3-small
      v
[6] CROSS-DOCUMENT ANALYSIS (not yet automated)
      |  NLI classification: entailment / contradiction / neutral
      |  Proposition clustering via HNSW nearest neighbor
      v
[7] ARGUMENTATION ANALYSIS (not yet automated)
      |  Walton scheme matching + critical question evaluation
      |  Fallacy detection on argument links
      v
[8] SYMMETRY BREAKING ENGINE (Sprint 129 integration)
      |  text_to_hilbert(claim) -> 384-dim unit vector
      |  compute_entropy(vec) -> stabilizer entropy
      |  compute_coherence(vec) -> coherence score
      |  detect_divergence(prior, new_claim) -> BreakReport
      v
[9] COGNITION DEFENDER (Sprint 129 integration)
      |  _classify_threat(report) -> NONE/LOW/MEDIUM/HIGH/CRITICAL
      |  _determine_action(threat, break_type) -> allow/challenge/block
      v
[10] WAR ENGINE GATE (epistemic quality check)
      |  RegEx-based hedging, source, manipulation pattern scoring
      v
VERDICT: allow / challenge / block
```

### 3.2 Claim Extraction Details

The `ClaimsEngine` (`backend/engine_lib/engines/claims_engine.py`) performs claim extraction via a three-step LLM pipeline:

1. **`_identify_claims(text, tags, kvp)`**: Sends article TEXT2 to Claude 3.5 Sonnet. Returns structured claims with:
   - `claim_text`: The exact claim
   - `claim_type`: `factual | causal | predictive | normative | attribution`
   - `source_role`: `title | headline | body | quote | caption`
   - `speaker`: Attribution (if identifiable)
   - `evidence_fragments`: Supporting text from the article

2. **`_score_bullshit_batch(claim_texts)`**: Batch scores all claims in one LLM call. Returns:
   - `bullshit_score`: 0.000 (solid fact) to 1.000 (pure bullshit)
   - `component_scores`: Breakdown by dimension (vagueness, unfalsifiable, etc.)
   - `evidence`: Key indicators
   - `explanation`: Justification

3. **`_identify_subclaims(claim_text)`**: Decomposes each claim into atomic verifiable units:
   - `subclaim_type`: `factual | interpretive | framing`
   - `verification_category`: How to verify (statistics, expert, document, etc.)

**Cognitive Warfare Enhancement:** When `use_cog_warfare_enhancement=True`, the ClaimsEngine enriches its LLM prompt with STPM signal detection data (manipulation signals, related exploits with H/F/D drive weights, component mapping hints). This is implemented but optional.

### 3.3 Symmetry Breaking Engine Integration (Sprint 129)

The SBE provides the "physics layer" for lie detection. The existing SBE code (`backend/engines/sbe.py`, `sbe_embedder.py`, `sbe_detector.py`) operates on text claims via Hilbert-space mapping.

#### Metrics to Compute Per Claim

| Metric | Function | Implementation | Range | Threshold |
|--------|----------|----------------|-------|-----------|
| **Stabilizer Entropy** | `compute_entropy(vec)` | Shannon entropy of |v_i|^2 distribution | [0, ~8.58] bits (for 384-dim) | > 3.0 = high_entropy |
| **Coherence** | `compute_coherence(vec)` | Self-inner-product of unit vector | [0, 1] | < 0.5 = incoherent |
| **Trajectory Drift** | `_mahalanobis_distance(v1, v2)` | Euclidean/Mahalanobis distance between prior and new state | [0, inf) | > 2.0 = violation |
| **Break Type** | `_classify_break(...)` | Priority: entropy_spike > coherence_collapse > orthogonal_jump > adversarial_drift | categorical | -- |

#### Magic Gap (M_gap)

```
M_gap = M_intrinsic - M_extrinsic
```

- `M_gap <= 0`: **Stabilizer State** -- claim fits the world-state geometry. Valid.
- `M_gap > 0`: **Magic State** -- claim occupies a position it "didn't earn through computational work." Fabrication signal.

**OPEN QUESTION:** The Magic Gap is currently **not implemented** as an explicit metric. The SBE approximates it via entropy group classification (low_entropy / nominal / high_entropy). Sprint 129 should decide whether to:
(a) Implement M_gap as a first-class computed metric (requires defining M_intrinsic and M_extrinsic concretely), or
(b) Continue using entropy groups as a proxy and document the theoretical gap.

#### Integration Flow

```python
# Pseudocode for Sprint 129 SBE integration
async def analyze_claim_with_sbe(
    claim_text: str,
    prior_state: CognitiveState | None,
    sbe: SymmetryBreakingEngine,
    defender: CognitionDefender,
) -> tuple[CognitiveState, DefenseVerdict]:
    """
    1. Embed claim into Hilbert space
    2. Measure entropy and coherence
    3. Detect divergence from prior state (if exists)
    4. Get defense verdict (allow/challenge/block)
    """
    # Step 1: Build cognitive state
    input_data = EngineInput.create(
        task="detect_symmetry_break",
        content=claim_text,
        metadata={"agent_id": "news_engine"},
    )
    result = await sbe.process(input_data)
    new_state = result.result  # CognitiveState

    # Step 2: Detect divergence (requires prior state)
    if prior_state is not None:
        break_report = detect_divergence(prior_state, claim_text, mapper, config)
        verdict = await defender.process(EngineInput.create(
            task="classify_threat",
            content=claim_text,
            metadata={"break_report": break_report.to_dict()},
        ))
        return new_state, verdict.result

    return new_state, DefenseVerdict(action="allow")
```

### 3.4 Argumentation-Level Lie Detection

Beyond per-claim scoring, the schema supports structural lie detection via argument graphs:

1. **Fallacy Detection**: `news.argument_link_fallacies` links detected fallacies (from a seeded dictionary of 15) to specific premise-conclusion edges with confidence scores.

2. **Walton Scheme Matching**: `news.scheme_instances` maps argument links to 8 Walton argumentation schemes. Each scheme has 3-5 critical questions. `news.scheme_cq_evaluations` records whether each CQ is `satisfied`, `failed`, or `unknown`.

3. **Argument Assessment**: `news.argument_assessments` provides per-link quality scores across four dimensions: strength, validity, relevance, sufficiency (each 0.0-1.0).

4. **Contradiction Detection**: `news.proposition_relations` tracks entailment/contradiction/neutral relationships between canonical propositions across documents. A claim that contradicts its own source's prior claims is a strong lie signal.

**OPEN QUESTION:** No engine currently automates steps 1-4 above. The schema exists but the LLM pipeline to populate these tables is not implemented. Sprint 129 should build an `ArgumentationEngine` or extend `ClaimsEngine` to handle argumentation analysis.

---

## 4. Integration with Event Spine

### 4.1 Required Event Emissions

Every News Engine pipeline stage must emit to the Event Spine via `spine.emit_fire_and_forget()`. The dual-write pattern (Postgres `sentinel.observations` + filesystem `events.jsonl`) is already implemented.

| Pipeline Stage | Event Type | Subject Type | Subject ID | Key Details |
|---------------|------------|--------------|------------|-------------|
| URL seeded | `invoke` | `engine` | `seeder_engine` | `{url, source_id}` |
| Scrape started | `invoke` | `engine` | `scraper_engine` | `{url, domain}` |
| Scrape completed | `complete` | `engine` | `scraper_engine` | `{url, status_code, response_size_bytes}` |
| Text extracted | `complete` | `engine` | `text_extractor_engine` | `{text_blob_id, extraction_method, word_count}` |
| Claims extracted | `complete` | `engine` | `claims_engine` | `{text_blob_id, claim_count, avg_bullshit_score}` |
| Embedding generated | `complete` | `engine` | `embedding_engine` | `{proposition_id, embedding_dim}` |
| SBE analysis | `complete` | `engine` | `sbe` | `{claim_id, entropy, coherence, verdict}` |
| Pipeline error | `error` | `engine` | `{engine_name}` | `{error_type, error_message, retry_count}` |

### 4.2 Cartographer Verification

The Cartographer (`mcp_servers/agents_mcp/cartographer_core.py`) can verify News Engine claims at three levels:

- **L1 (File Existence):** Verify that `events.jsonl` entries exist for claimed pipeline runs.
- **L2 (Schema Validity):** Verify that output records match expected schemas (claims have bullshit_score, text_blobs have TEXT1/2/3).
- **L3 (DB Row Verification):** `SELECT count(*) FROM news.claims WHERE site_scrape_url_id = $1` must match claimed extraction counts.

### 4.3 BLOB Protocol Integration

The News Engine should submit BLOBs for calibration:

- **BLOB-1 (Commitment):** Before processing a batch: predicted claim count, predicted average bullshit score, predicted processing time.
- **BLOB-2 (Outcome):** After processing: actual claim count, actual average bullshit score, actual processing time, error count.

Brier score tracks calibration drift over time.

---

## 5. Sprint 129 Implementation Plan

### 5.1 New Engine: `NewsEngine` (Orchestrator)

```python
# backend/engines/news_engine.py
from backend.engines.base import Engine, EngineInput, EngineOutput

class NewsEngine(Engine):
    """
    Orchestrator engine for the full news pipeline.
    Coordinates: Ingest -> Scrape -> Extract -> Claims -> Embed -> SBE -> Verdict

    Registered as 'news_engine' in EngineRegistry.
    """
    name = "news_engine"

    async def process(self, input: EngineInput) -> EngineOutput:
        task = input.task
        if task == "ingest_url":
            return await self._ingest_url(input)
        elif task == "ingest_rss":
            return await self._ingest_rss(input)
        elif task == "run_pipeline":
            return await self._run_full_pipeline(input)
        elif task == "analyze_document":
            return await self._analyze_document(input)
        else:
            raise ValueError(f"Unknown task: {task}")
```

### 5.2 New Migration: `007_sources_documents.py`

Creates the `news.sources` and `news.documents` tables (see Section 2.2). This unblocks migrations 003 and 004 which reference these tables.

**CRITICAL:** Migration ordering must be verified. Migrations 003/004 reference `news.documents` and `news.sources`, but those tables do not exist in migrations 001/002. Either:
(a) Migration 007 must be run before 003/004 (requires re-sequencing), or
(b) The FK references in 003/004 were added assuming these tables already exist from a different migration chain.

This must be investigated before Sprint 129 proceeds.

### 5.3 Deliverables (Ordered by Priority)

| Priority | Deliverable | Engine/File | Dependencies |
|----------|------------|-------------|--------------|
| P0 | Create `news.sources` and `news.documents` tables | `alembic_news/versions/007_sources_documents.py` | None (blocks everything) |
| P0 | `NewsEngine` orchestrator | `backend/engines/news_engine.py` | Engine base class |
| P1 | RSS ingest adapter | `backend/engines/adapters/rss_adapter.py` | `feedparser`, `news.sources` table |
| P1 | SBE integration for claim analysis | Extend `ClaimsEngine` or `NewsEngine` | `sbe.py`, `sbe_embedder.py`, `cognition_defender.py` |
| P1 | Event Spine emission from all pipeline stages | Modify existing engines | `event_spine.py` |
| P2 | Firecrawl adapter | `backend/engines/adapters/firecrawl_adapter.py` | Firecrawl API key |
| P2 | Semantic dedup engine | `backend/engines/dedup_engine.py` | pgvector, HNSW index |
| P3 | Argumentation analysis engine | `backend/engines/argumentation_engine.py` | ClaimsEngine, argument schema |
| P3 | Document-level scoring aggregation | Extend `NewsEngine` | `news.document_scores` |

---

## 6. Open Questions / Risks

### 6.1 BLOCKING

| # | Question | Impact | Owner |
|---|----------|--------|-------|
| OQ-1 | **`news.sources` and `news.documents` tables do not exist.** Migrations 003/004 reference them via FK. Were these tables created by a migration outside `alembic_news/`? If not, migrations 003-006 will fail. | Blocks all actor/document/quote functionality | Sprint 129 Builder |
| OQ-2 | **Migration sequencing.** If `news.sources`/`news.documents` must precede 003/004, the existing migration chain (001->002->003->004->005->006) is broken. May require migration re-sequencing or a fixup migration. | Blocks DB setup | Sprint 129 Builder |

### 6.2 HIGH

| # | Question | Impact | Owner |
|---|----------|--------|-------|
| OQ-3 | **Magic Gap (M_gap) implementation.** The SBE spec defines `M_gap = M_intrinsic - M_extrinsic`, but neither M_intrinsic nor M_extrinsic has a concrete formula in code. Entropy groups are used as a proxy. Is this sufficient for news claim analysis? | Affects lie detection accuracy | Theorist / SADC |
| OQ-4 | **LLM cost for claims pipeline.** Claude 3.5 Sonnet is called 3x per text blob (identify, score, subclaims). At scale (1000+ URLs/day), this could be $50-100/day. Should we tier-route: use Haiku for initial extraction, Sonnet for scoring only on high-BS claims? | Affects EFF | Blackrod |
| OQ-5 | **War Engine is RegEx-only.** The War Engine scores epistemic quality via pattern matching. It cannot detect semantic manipulation. For news analysis, this is inadequate. Should Sprint 129 upgrade WE to use SBE-backed semantic analysis? | Affects detection quality | SADC |

### 6.3 MEDIUM

| # | Question | Impact | Owner |
|---|----------|--------|-------|
| OQ-6 | **Firecrawl vs. aiohttp.** When should we use Firecrawl (JS rendering, expensive) vs. aiohttp (static HTML, free)? Need a decision function based on domain characteristics. | Affects ingestion cost | Builder |
| OQ-7 | **Proposition dedup threshold.** The HNSW index exists but no automatic merge logic. What cosine similarity threshold constitutes "same claim"? (Suggested: 0.95 for exact dedup, 0.85 for semantic dedup with human review). | Affects claim quality | Theorist |
| OQ-8 | **Prior state for SBE.** The SBE's `detect_divergence()` requires a prior `CognitiveState`. For news claims, what is the "prior"? Options: (a) the source's historical claim embedding centroid, (b) the document's first claim, (c) a global "ground truth" reference frame. | Affects SBE accuracy | Theorist |
| OQ-9 | **H/F/D drive weights.** The cognitive warfare module defines Hunger/Fear/Desire weights per exploit, and `news.documents` has `drive_h/f/d` columns, but no engine computes these for news articles. Should Sprint 129 implement drive scoring? | Affects cognitive warfare integration | SADC |
| OQ-10 | **Causal Entropy metric.** The SBE spec defines Causal Entropy as "provenance verification" (measuring computational steps required to generate a claim vs. steps recorded). This is not implemented. Is it needed for Sprint 129 or is it a future sprint item? | Affects provenance chain | Theorist |

### 6.4 LOW

| # | Question | Impact | Owner |
|---|----------|--------|-------|
| OQ-11 | **Twitter/X and Telegram adapters.** Source documents mention these as ingestion sources but provide no technical detail. Defer to Sprint 130+? | Scope control | Product Owner |
| OQ-12 | **Trends Watcher agent.** Documents describe an autonomous agent scanning claims + observations for "semiotic arbitrage" (high demand, low supply of rigorous content). No implementation exists. Sprint 129 or later? | Content strategy | Cartographer |

---

## Appendix A: Existing Engine File Paths

```
backend/engine_lib/base/engine.py                    -- Abstract Engine base (FOR UPDATE SKIP LOCKED)
backend/engine_lib/engines/__init__.py                -- Engine registry
backend/engine_lib/engines/scraper_engine.py          -- HTML fetcher (aiohttp, domain rate limits)
backend/engine_lib/engines/text_extractor_engine.py   -- Text extraction (trafilatura + newspaper4k)
backend/engine_lib/engines/claims_engine.py           -- Claim extraction + bullshit scoring (Claude 3.5 Sonnet)
backend/engine_lib/engines/embedding_engine.py        -- Vector embeddings (OpenAI/Voyage, pgvector)
backend/engine_lib/engines/seeder_engine.py           -- URL seeding from markdown files
backend/engine_lib/engines/maintenance_engine.py      -- Pipeline health

backend/engines/base.py                               -- Engine ABC (ADR-034-001 standard)
backend/engines/sbe.py                                -- Symmetry Breaking Engine
backend/engines/sbe_embedder.py                       -- Hilbert Mapper (384-dim)
backend/engines/sbe_detector.py                       -- Break Detector (Mahalanobis)
backend/engines/cognition_defender.py                  -- Defense verdicts (allow/challenge/block)
backend/engines/we.py                                 -- War Engine (RegEx epistemic scoring)
backend/engines/claims.py                             -- Claims Engine (unified, stub)

mcp_servers/agents_mcp/event_spine.py                 -- Event Spine (dual-write)
mcp_servers/agents_mcp/cartographer_core.py           -- Congruence validation (L1/L2/L3)
```

## Appendix B: Alembic Migration Chain

```
alembic_news/versions/
  001_news_pipeline_schema.py       -- Core pipeline: urls, scrapes, blobs, claims, scores, subclaims
  002_argumentation_foundation.py   -- Argumentation: fallacies, extraction_runs, propositions, mentions, links
  003_actor_normalization.py        -- Actors: entities, aliases, authors, doc/actor/source scores
  004_quotes_mentions.py            -- Quotes: speech acts, quote_mentions, actor_mentions, profiles
  005_relations_embeddings.py       -- Vectors: pgvector, proposition embeddings, NLI relations
  006_argument_schemes.py           -- Schemes: Walton schemes, CQs, instances, assessments, clusters
```

## Appendix C: SBE Configuration Constants

```python
# SBEConfig defaults (backend/engines/sbe.py)
model_name = "all-MiniLM-L6-v2"        # 384-dim embedding
distance_threshold = 2.0                 # Mahalanobis distance trigger
coherence_threshold = 0.5               # Below = incoherent
entropy_threshold = 3.0                  # Above = high_entropy

# DefenseConfig defaults (backend/engines/cognition_defender.py)
distance_threshold = 2.0
coherence_floor = 0.3                    # Below = coherence_collapse
entropy_ceiling = 4.0
auto_block_types = ("orthogonal_jump", "coherence_collapse")
challenge_types = ("entropy_spike", "adversarial_drift")
epistemic_floor = 0.4

# Embedding dimensions
SBE: 384-dim (all-MiniLM-L6-v2, sentence-transformers)
News propositions: 1536-dim (OpenAI text-embedding-3-small)
```

**NOTE:** The SBE uses 384-dim embeddings while news propositions use 1536-dim. Sprint 129 must decide whether to: (a) run SBE on its own 384-dim embeddings of claim text (separate from the 1536-dim proposition embeddings), or (b) adapt SBE to accept 1536-dim vectors. Option (a) is recommended because the SBE's thresholds are calibrated for 384-dim.
