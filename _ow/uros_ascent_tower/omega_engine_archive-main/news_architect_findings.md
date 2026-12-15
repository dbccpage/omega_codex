# News Architect Team -- Reconnaissance Findings

**Date:** 2026-02-08
**Sprint:** 130
**Team:** The News Architect (3 agents)
**Status:** COMPLETE

---

## Agent Roster

| Agent | Codename | Mission | Status |
|-------|----------|---------|--------|
| Agent 1 | **The Plumber** | Audit existing scraping/ingestion infrastructure | COMPLETE |
| Agent 2 | **The Epistemologist** | Research scoring logic, schema, LLM patterns | COMPLETE |
| Agent 3 | **The Strategist** | Research sprint format, architecture context | COMPLETE |

---

## Agent 1: The Plumber -- Ingestion Infrastructure Audit

### Scraping Code Inventory

#### `backend/engine_lib/engines/` (Core Pipeline -- 7 engines)

| Engine | File | Input | Output | Status |
|--------|------|-------|--------|--------|
| SeederEngine | `seeder_engine.py` | Markdown URL files | `news.site_scrape_urls` | WORKING |
| ScraperEngine | `scraper_engine.py` | `site_scrape_urls` | `news.raw_scrapes` | WORKING |
| TextExtractorEngine | `text_extractor_engine.py` | `raw_scrapes` | `news.text_blobs` | WORKING |
| ClaimsEngine | `claims_engine.py` | `text_blobs` | `news.claims/claim_scores/subclaims` | WORKING |
| EmbeddingEngine | `embedding_engine.py` | `claims` | `news.propositions` (pgvector) | WORKING |
| QuotesEngine | `quotes_engine.py` | `text_blobs` | quotes table | WORKING |
| MaintenanceEngine | `maintenance_engine.py` | (monitoring) | (health checks) | WORKING |

#### `backend/news/` (RSS & Data Models)

| File | Purpose | Key Functions |
|------|---------|---------------|
| `rss_parser.py` | RSS/Atom feed parser using `feedparser` | `parse_feed()` -> `ParsedDocument` dataclass |
| `ingestion.py` | CLI orchestrator for RSS polling | `run_ingestion()` reads `news.sources`, inserts `news.documents` |
| `schemas.py` | Pydantic models (100+ response models) | Full API domain coverage |
| `url_scraper.py` | Sprint URL configuration | Hardcoded test URLs |

#### `backend/scrapers/` (Profile Scrapers)

| File | Purpose |
|------|---------|
| `aff_scraper.py` | Adult Friend Finder profile HTML parser (React + static) |
| `profile_analyzer.py` | Secondary profile analysis |

### Key Finding: Writes to `news.raw_scrapes`

**YES.** `ScraperEngine.mark_success()` writes raw HTML to `news.raw_scrapes`. The full write chain is:

```
SeederEngine -> news.site_scrape_urls (status=pending)
ScraperEngine -> news.raw_scrapes (status=pending) + site_scrape_urls (status=scraped)
TextExtractorEngine -> news.text_blobs (status=pending) + raw_scrapes (status=done)
ClaimsEngine -> news.claims + news.claim_scores + news.subclaims + text_blobs (status=done)
```

### Worker Architecture Pattern

All engines use the same base pattern:

```python
async def run(self):
    while True:
        async with self.pool.acquire() as conn:
            row = await self.acquire_job(conn)  # FOR UPDATE SKIP LOCKED
            if row:
                await self.process_job(conn, row)
            else:
                await asyncio.sleep(self.poll_interval)
```

**Characteristics:**
- Async (asyncio + aiohttp)
- No external queue (PostgreSQL IS the queue)
- `FOR UPDATE SKIP LOCKED` prevents race conditions
- Configurable poll intervals (1-5s)
- Per-domain rate limiting via `asyncio.Semaphore`
- Retry with exponential backoff

### RSS Feed Polling

**Existing code:** `backend/news/ingestion.py`
- One-shot CLI invocation (not a daemon)
- CLI: `python -m backend.news.ingestion [--source reuters] [--dry-run]`
- Dedup via `content_hash` (SHA-256)
- **Missing:** No scheduled polling (no cron/APScheduler/daemon)

### Dependency Warning

`feedparser`, `trafilatura`, and `newspaper4k` are referenced in code and in `pyproject.toml` mypy overrides, but are **NOT listed in `requirements.txt`**. They may be installed but are undocumented.

### API Endpoints (backend/api/news.py)

| Endpoint | Method | Purpose |
|----------|--------|---------|
| `/api/news/sources` | POST/GET | Source CRUD |
| `/api/news/sources/{id}` | GET/PATCH/DELETE | Source detail |
| `/api/news/pipeline/status` | GET | Pending counts per stage |
| `/api/news/pipeline/seed` | POST | Seed URLs into queue |
| `/api/news/text-blobs` | GET | Paginated text blob list |
| `/api/news/text-blobs/{id}` | GET | Detail with claims/quotes |
| `/api/news/similarity/search` | POST | pgvector similarity search |

---

## Agent 2: The Epistemologist -- Schema & Scoring Logic

### news.claim_scores (Exact DDL)

```sql
CREATE TABLE news.claim_scores (
    id BIGSERIAL PRIMARY KEY,
    claim_id BIGINT NOT NULL REFERENCES news.claims(id) ON DELETE CASCADE,
    bullshit_score NUMERIC NOT NULL,
    component_scores JSONB,
    evidence JSONB,
    score_explanation TEXT NOT NULL,
    llm_model TEXT NOT NULL,
    prompt_version TEXT NOT NULL,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);
CREATE INDEX idx_claim_scores_claim ON news.claim_scores(claim_id);
CREATE INDEX idx_claim_scores_score ON news.claim_scores(bullshit_score);
```

**Comment:** "Frankfurtian bullshit scores for claims"

### news.text_blobs (Exact DDL)

```sql
CREATE TABLE news.text_blobs (
    id BIGSERIAL PRIMARY KEY,
    site_scrape_url_id BIGINT NOT NULL REFERENCES news.site_scrape_urls(id) ON DELETE CASCADE,
    text1_raw TEXT NOT NULL,
    text2_html TEXT NOT NULL,
    text3_dedup TEXT NOT NULL,
    tags JSONB NOT NULL,
    kvp JSONB NOT NULL,
    status TEXT NOT NULL DEFAULT 'pending'
        CHECK (status IN ('pending', 'processing', 'done', 'error')),
    extraction_method TEXT NOT NULL,
    extraction_version TEXT NOT NULL,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    retry_count INT NOT NULL DEFAULT 0,
    last_error_at TIMESTAMPTZ,
    error_message TEXT
);
```

**Text field definitions:**
- `text1_raw`: Raw extracted text (from trafilatura)
- `text2_html`: HTML-cleaned text (**used by ClaimsEngine for claim extraction**)
- `text3_dedup`: Deduplicated/canonical text (normalized for cross-document comparison, linked to `news.propositions`)

### news.claims (Exact DDL)

```sql
CREATE TABLE news.claims (
    id BIGSERIAL PRIMARY KEY,
    site_scrape_url_id BIGINT NOT NULL REFERENCES news.site_scrape_urls(id) ON DELETE CASCADE,
    claim_text TEXT NOT NULL,
    claim_index INT NOT NULL,
    claim_type TEXT,
    source_role TEXT,
    speaker TEXT,
    evidence_fragments JSONB,
    llm_model TEXT NOT NULL,
    prompt_version TEXT NOT NULL,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    UNIQUE (site_scrape_url_id, claim_index)
);
```

### news.subclaims (Exact DDL)

```sql
CREATE TABLE news.subclaims (
    id BIGSERIAL PRIMARY KEY,
    claim_id BIGINT NOT NULL REFERENCES news.claims(id) ON DELETE CASCADE,
    subclaim_type TEXT NOT NULL,
    subclaim_text TEXT NOT NULL,
    subclaim_index INT NOT NULL,
    ambiguity_flags JSONB,
    verification_category TEXT[],
    justification TEXT,
    llm_model TEXT NOT NULL,
    prompt_version TEXT NOT NULL,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);
```

### STPM Bayesian Engine Pattern (Reference)

The STPM scoring uses log-odds Bayesian formulation:

```
log(P/(1-P)) = log(prior_odds) + sum(log(LR_i))
where LR_i = weight-to-likelihood-ratio conversion
```

- Default prior: 0.50
- Signal weights: 0.10-0.25 range (small incremental evidence)
- Thresholds: 0.95 (BAIL), 0.80 (CAUTION)
- **Key difference from ClaimsEngine:** STPM accumulates many small signals; ClaimsEngine uses 0.0-1.0 direct scoring per dimension

### Existing LLM Prompt Templates

Three production prompts exist in `backend/engine_lib/engines/claims_engine.py`:

1. **Claim extraction** (`_build_identify_claims_prompt`, line 288): Extracts claims with type, speaker, evidence
2. **Bullshit scoring** (`_build_score_bullshit_prompt`, line 325): Scores 0.000-1.000 with component breakdown
3. **Subclaim decomposition** (`_build_subclaims_prompt`, line 432): Decomposes claims into atomic subclaims

**Optional enhancement:** Cognitive Warfare context injection (lines 318-428) -- injects detected manipulation signals (H/F/D weights) into the scoring prompt.

### War Engine (backend/engines/we.py) -- RegEx Scoring

Deterministic epistemic scoring (no LLM):

```python
HEDGING_PATTERNS = [r"\b(might|may|could|possibly|perhaps)\b", ...]
MANIPULATION_PATTERNS = [r"\b(always|never|everyone|BREAKING|SHOCKING)\b", ...]
SOURCE_PATTERNS = [r"\[[\d]+\]", r"according to", ...]

score = 0.5 + hedging_bonus + citation_bonus - manipulation_penalty
```

All content-producing engines call War Engine before output.

### Unified Engine Base (backend/engines/base.py)

```python
class Engine(ABC):
    name: str  # Must be defined by subclasses

    @abstractmethod
    async def process(self, input: EngineInput) -> EngineOutput: ...

    async def call_engine(self, engine_name: str, input: EngineInput) -> EngineOutput: ...
    async def get_epistemic_score(self, content: str) -> float: ...
    async def submit_blob1(self, task_code: str, predictions: dict) -> str: ...
    async def submit_blob2(self, eval_id: str, actuals: dict) -> float: ...
```

Features: immutable I/O, UUID correlation, inter-engine communication, BLOB calibration protocol.

### Current Engine Inventory (backend/engines/__init__.py)

| Engine | name | Sprint | Status |
|--------|------|--------|--------|
| WarEngine | `war_engine` | 103 | Live (RegEx) |
| ClaimsEngine | `claims_engine` | 105 | **SIMULATED** (length-based heuristic) |
| EmbeddingEngine | `embedding_engine` | 105 | Simulated (random vectors) |
| DiamondPressEngine | `diamond_press` | 119 | Live |
| SymmetryBreakingEngine | `symmetry_breaking` | 120 | Live |
| TaskRouterEngine | `task_router` | 121/127 | Live |
| LocalInferenceEngine | `local_inference` | 121 | Live |

**Critical note:** The unified `ClaimsEngine` at `backend/engines/claims.py` is **SIMULATED** (uses `len(claim) / 200.0` heuristic). The **real** implementation is in the deprecated `backend/engine_lib/engines/claims_engine.py`.

---

## Agent 3: The Strategist -- Sprint Format & Architecture Context

### Sprint Plan Template

Based on analysis of sprints 121-127, the canonical format is:

```
1. Header (Sprint #, codename, date, branch, points)
2. Sprint Goal (1-2 sentences, value-driven)
3. [Optional] ADRs (architectural decisions)
4. Stories Table (number, points, priority, title)
5. Story Details (user story, files, implementation, AC, tests)
6. Execution Strategy (batch/parallel order)
7. Quality Gates (lint, type, test, count, CI)
8. File Inventory (modified + new)
9. Technical Dependencies (existing components)
10. Verification Checklist
```

**Story numbering:** `STORY-{SPRINT}-{SEQ}` (Fibonacci points: 2,3,5,8)

**Recent capacity:** 21-28 points per sprint (4-7 stories)

### Existing News Engine Implementation Status

| Component | Status | Location |
|-----------|--------|----------|
| ScraperEngine | WORKING | `backend/engine_lib/engines/scraper_engine.py` |
| TextExtractorEngine | WORKING | `backend/engine_lib/engines/text_extractor_engine.py` |
| ClaimsEngine (real) | WORKING | `backend/engine_lib/engines/claims_engine.py` |
| EmbeddingEngine | WORKING | `backend/engine_lib/engines/embedding_engine.py` |
| SeederEngine | WORKING | `backend/engine_lib/engines/seeder_engine.py` |
| DiamondPressEngine | WORKING | `backend/engines/diamond_press.py` |
| SBE | WORKING | `backend/engines/sbe.py` |
| ContentGateOrchestrator | WORKING | `backend/engines/content_gates.py` |
| GodPipelineEngine | WORKING | `backend/engines/god_pipeline.py` |
| Trends Watcher | ASPIRATIONAL | No code exists |
| Cartographer Market Model | ASPIRATIONAL | No code exists |
| Flash Council | ASPIRATIONAL | No code exists |

### Architecture Principles

1. **All engines inherit `Engine` ABC** and register in `EngineRegistry`
2. **Database-driven concurrency:** `FOR UPDATE SKIP LOCKED` (PostgreSQL as queue)
3. **Pipeline: SeederEngine -> ScraperEngine -> TextExtractorEngine -> ClaimsEngine -> EmbeddingEngine**
4. **Quality gates are sequential, halt-on-first-fail**
5. **SBE truth verification per-paragraph chunking** against outline embedding
6. **EFF is efficiency-based** (fewer iterations = better), not revenue-vs-cost

### Key Architectural Decision

The legacy `engine_lib` engines use `backend/engine_lib/base/engine.py` (deprecated base). The unified engines use `backend/engines/base.py`. Sprint 130 builds on the **unified base** -- this is a deliberate migration forward.

### News & Monetization Spec Highlights

From `.anomalon/engines/news_and_monetization.md`:

- **Semiotic Arbitrage Model:** Detect market gaps (high demand + low supply of rigorous content)
- **Economic Fitness Function:** `EFF = Y_projected / C_life` with 2x buffer deploy trigger
- **Metabolic Gate (Blackrod):** Three-stage validation before deployment
- **God Pipeline:** 7-stage master orchestrator (GENERATE -> EXTRACT -> HARDEN -> RENDER -> VERIFY -> GATE -> PUBLISH)

---

## Cross-Agent Consensus: Risks & Recommendations

### Risk 1: Source ID Type Mismatch (HIGH)

**Finding (Plumber + Epistemologist):** The `news.sources` table may use a different PK type (UUID vs BIGSERIAL) than `news.site_scrape_urls.source_id` (BIGINT). This must be investigated by checking the actual DDL before STORY-130-001 coding begins.

**Recommendation:** Run `\d news.sources` and `\d news.site_scrape_urls` in psql to confirm column types.

### Risk 2: Undocumented Dependencies (HIGH)

**Finding (Plumber):** `feedparser`, `trafilatura`, and `newspaper4k` appear in `pyproject.toml` mypy overrides but NOT in `requirements.txt`. They are imported in production code.

**Recommendation:** Verify they are installed (`pip show feedparser trafilatura newspaper4k`). Add to `requirements.txt` if missing.

### Risk 3: Simulated vs. Real Engine Confusion (MEDIUM)

**Finding (Epistemologist):** Two `ClaimsEngine` implementations exist:
- `backend/engines/claims.py` -- **SIMULATED** (length-based heuristic, useless for production)
- `backend/engine_lib/engines/claims_engine.py` -- **REAL** (Anthropic API, 3-phase pipeline)

The Sprint 130 `ClaimsJudge` replaces the simulated version with a real implementation on the unified base.

**Recommendation:** The new `claims_judge.py` should be clearly distinguished from the existing `claims.py` to avoid confusion.

### Risk 4: No Scheduled Polling (MEDIUM)

**Finding (Plumber):** RSS feed polling is currently manual CLI invocation only. No daemon, no cron, no APScheduler.

**Recommendation:** The `FeedManager.run_forever()` method provides a daemon mode. Consider systemd unit file or Docker entrypoint for production deployment.

---

## File Index: Key Files for Sprint 130 Development

### Must-Read Before Coding

| File | Why |
|------|-----|
| `backend/engines/base.py` | Unified Engine base class (extend this) |
| `backend/engine_lib/engines/claims_engine.py` | Real ClaimsEngine reference (3-phase pipeline, prompts, DB writes) |
| `backend/engine_lib/engines/scraper_engine.py` | ScraperEngine reference (aiohttp, rate limiting, FOR UPDATE SKIP LOCKED) |
| `backend/engine_lib/engines/text_extractor_engine.py` | TextExtractor reference (trafilatura + newspaper4k) |
| `backend/news/rss_parser.py` | RSS parsing reference (feedparser integration) |
| `backend/news/ingestion.py` | Feed polling orchestration reference |
| `alembic_news/versions/001_news_pipeline_schema.py` | All table DDL (the ground truth) |

### Reference Only

| File | Why |
|------|-----|
| `backend/engines/we.py` | War Engine -- regex-based epistemic scoring |
| `backend/engines/claims.py` | SIMULATED ClaimsEngine (do not use as reference) |
| `backend/news/schemas.py` | Pydantic response models (100+) |
| `backend/api/news.py` | FastAPI endpoints (CRUD, pipeline status) |
| `cli/news_pipeline.py` | CLI pipeline runner |
