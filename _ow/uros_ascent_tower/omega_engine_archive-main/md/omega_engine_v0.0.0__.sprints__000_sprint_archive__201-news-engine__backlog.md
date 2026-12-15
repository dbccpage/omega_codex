# Sprint 130 Plan: "The Ears -- News Engine Ingestion & Epistemic Audit"

**Date:** 2026-02-08
**Branch:** `sprint-130`
**Points:** 21
**Prerequisites:** Sprint 125 (Event Spine), news database schema (migrations 001-006 live)

---

## Sprint Goal

> Wire the backend to fill the `news.*` tables. Move from "1000 Agents Scraping" (bad) to "Python Scraper -> LLM Judge" (good). Four Tier-0 Python modules form a complete chain: Feed -> Scrape -> Extract -> Judge.

---

## Executive Summary

The `news` database schema is complete: 6 Alembic migrations, 20+ tables, monitoring views, full pipeline state machine. A working UI exists. Existing `engine_lib` engines (ScraperEngine, TextExtractorEngine, ClaimsEngine) provide production-quality reference implementations. The `news.sources` table has RSS feed URLs. The `backend/news/rss_parser.py` has working `feedparser` integration. The `backend/news/ingestion.py` orchestrator reads sources and inserts documents.

**What is missing is the unified chain.** Four standalone modules, each reading from one table and writing to the next, each independently runnable via CLI, each extending the unified `Engine` base class from `backend/engines/base.py`. No monolith orchestrator -- each module owns one stage.

**Architecture: "The Chain"**
```
feed_manager.py       scrape_worker.py     text_processor.py     claims_judge.py
(RSS/URL -> Queue)    (Queue -> Raw HTML)  (Raw HTML -> Text)    (Text -> Scores)
       |                     |                    |                     |
news.site_scrape_urls  news.raw_scrapes    news.text_blobs      news.claims
  status=pending         status=pending      status=pending      news.claim_scores
       ->scraped            ->done              ->done            news.subclaims
```

---

## ADR-130-001: Tier-0 Python Workers on Existing Schema

**Context:** The `news.*` schema is already deployed (6 migrations). Existing `engine_lib` engines provide reference patterns but live on a deprecated base class. The user wants new modules on the unified `Engine` base class (`backend/engines/base.py`).

**Decision:** Build four new modules in `backend/engines/` extending the unified `Engine` base. Each module is a standalone worker that:
1. Reads pending rows from its input table using `FOR UPDATE SKIP LOCKED`
2. Processes them (HTTP fetch, text extraction, or LLM call)
3. Writes results to its output table
4. Updates status on the input row

**Constraints:**
- MUST use existing `news.*` tables -- **no new Alembic migrations**
- MUST use `FOR UPDATE SKIP LOCKED` for concurrent worker safety
- MUST NOT import from `backend/engine_lib/` (deprecated path -- reference only)
- MUST use `asyncpg` for database access

---

## ADR-130-002: Frankfurtian Bullshit Detection (Signal vs. Noise)

**Context:** The ClaimsJudge must score claims. The scoring criteria must be politically neutral.

**Decision:** Adopt Harry Frankfurt's definition: bullshit is **indifference to truth**, not lying. The Judge scores along six dimensions of epistemic quality:

| Dimension | Question | Weight |
|-----------|----------|--------|
| `falsifiability` | Can this claim be tested against evidence? | 0.25 |
| `specificity` | Does it cite specific numbers, dates, sources? | 0.20 |
| `source_attribution` | Is the claim attributed to a named, verifiable source? | 0.20 |
| `hedging_honesty` | Does the speaker acknowledge uncertainty where appropriate? | 0.15 |
| `emotional_loading` | Is language designed to bypass rational evaluation? | 0.10 |
| `internal_consistency` | Does the claim contradict other claims in the same article? | 0.10 |

**Output:** `bullshit_score` 0.000 (solid, evidence-backed) to 1.000 (pure epistemic void).

**Rationale:** Orthogonal to political bias. A Fox News article with specific citations scores better than a progressive op-ed with vague appeals. **Judge Signal vs. Noise. Not Tribe vs. Tribe.**

Full specification: `docs/specs/epistemic_scoring_v1.md`

---

## Stories

| Story | Points | Priority | Description |
|-------|--------|----------|-------------|
| STORY-130-001 | 5 | P0 | **The Feeder**: `feed_manager.py` -- RSS -> `news.site_scrape_urls` |
| STORY-130-002 | 5 | P0 | **The Scraper**: `scrape_worker.py` -- Pending URLs -> `news.raw_scrapes` |
| STORY-130-003 | 5 | P1 | **The Extractor**: `text_processor.py` -- Raw HTML -> `news.text_blobs` |
| STORY-130-004 | 6 | P0 | **The Judge**: `claims_judge.py` -- Clean Text -> Frankfurtian Scores |

---

## Story Details

### STORY-130-001: The Feeder -- `feed_manager.py` (5 pts, P0)

**As a** news pipeline operator
**I want** a FeedManager that polls RSS feeds and queues new URLs
**So that** the pipeline has a continuous stream of content

**New files:**
- `backend/engines/feed_manager.py`
- `tests/test_feed_manager.py`

**Reference code (DO NOT import):**
- `backend/news/rss_parser.py` -- `parse_feed()` using `feedparser`, `ParsedDocument` dataclass
- `backend/news/ingestion.py` -- `run_ingestion()` reading `news.sources`, inserting `news.documents`
- `backend/engine_lib/engines/seeder_engine.py` -- markdown URL parser with UPSERT

**Database interaction:**
- **Reads:** `news.sources` WHERE `is_active = true` AND `feed_url IS NOT NULL`
- **Writes:** `news.site_scrape_urls` (`source_id`, `code`, `url`, `status='pending'`)
- **Dedup:** `ON CONFLICT (source_id, url) DO NOTHING` (existing UNIQUE constraint)
- **Updates:** `news.sources.last_ingested_at` after each poll

**Implementation:**

```python
class FeedManager(Engine):
    """Polls RSS feeds and inserts new URLs into the scraping queue.

    Reads: news.sources WHERE is_active = true AND feed_url IS NOT NULL
    Writes: news.site_scrape_urls (status='pending')
    Dedup: ON CONFLICT (source_id, url) DO NOTHING
    """
    name = "feed_manager"

    async def run_once(self) -> bool:
        sources = await self._get_active_sources()
        if not sources:
            return False
        total_new = 0
        for source in sources:
            entries = await self._poll_feed(source["feed_url"])
            inserted = await self._insert_urls(
                source["source_id"], source["code"], entries
            )
            total_new += inserted
            await self._update_last_crawled(source["source_id"])
        return total_new > 0
```

**Acceptance Criteria:**
- [ ] Extends `Engine` base class, `name = "feed_manager"`
- [ ] `run_once()` polls all active sources from `news.sources`
- [ ] Uses `feedparser` for RSS/Atom parsing
- [ ] Inserts into `news.site_scrape_urls` with `ON CONFLICT DO NOTHING`
- [ ] Updates `news.sources.last_ingested_at`
- [ ] One feed failure does not abort the cycle
- [ ] `run_forever()` polls on configurable interval (default 5 min)
- [ ] CLI: `python -m backend.engines.feed_manager`
- [ ] 10+ tests, mock `feedparser` and `asyncpg`

---

### STORY-130-002: The Scraper -- `scrape_worker.py` (5 pts, P0)

**As a** news pipeline
**I want** a ScrapeWorker that fetches HTML for pending URLs
**So that** raw article content is stored for text extraction

**New files:**
- `backend/engines/scrape_worker.py`
- `tests/test_scrape_worker.py`

**Reference code (DO NOT import):**
- `backend/engine_lib/engines/scraper_engine.py` -- aiohttp, per-domain semaphores, `FOR UPDATE SKIP LOCKED`

**Database interaction:**
- **Reads:** `news.site_scrape_urls` WHERE `status = 'pending'` (`FOR UPDATE SKIP LOCKED`)
- **Writes:** `news.raw_scrapes` (`site_scrape_url_id`, `scraped`, `status='pending'`, `scrape_engine_version='v2'`)
- **Updates:** `news.site_scrape_urls.status` -> `'scraped'` | `'error'`

**Implementation:**

```python
class ScrapeWorker(Engine):
    """Fetches HTML for pending URLs and stores in raw_scrapes.

    Reads: news.site_scrape_urls WHERE status='pending' (FOR UPDATE SKIP LOCKED)
    Writes: news.raw_scrapes
    Updates: site_scrape_urls.status -> 'scraped' | 'error'
    """
    name = "scrape_worker"

    _default_concurrency: int = 5
    _domain_overrides: dict[str, int] = {"nytimes.com": 2, "reuters.com": 3}

    async def run_once(self) -> bool:
        async with self._pool.acquire() as conn:
            row = await conn.fetchrow("""
                WITH job AS (
                    SELECT id, source_id, code, url
                    FROM news.site_scrape_urls
                    WHERE status = 'pending'
                    ORDER BY created_at
                    FOR UPDATE SKIP LOCKED
                    LIMIT 1
                )
                UPDATE news.site_scrape_urls AS t
                SET status = 'scraping', scrape_started_at = NOW()
                FROM job WHERE t.id = job.id
                RETURNING job.*
            """)
            if not row:
                return False
            # fetch, store, mark success/error
            ...
```

**Acceptance Criteria:**
- [ ] Extends `Engine`, `name = "scrape_worker"`
- [ ] `FOR UPDATE SKIP LOCKED` for concurrent safety
- [ ] `aiohttp` for async HTTP fetching
- [ ] Per-domain rate limiting via `asyncio.Semaphore`
- [ ] User-Agent rotation (3+ user agents)
- [ ] 30s timeout per request
- [ ] Stores HTML in `news.raw_scrapes.scraped`
- [ ] Updates `site_scrape_urls.status` and `retry_count`
- [ ] CLI: `python -m backend.engines.scrape_worker --workers 5`
- [ ] 10+ tests, mock `aiohttp.ClientSession`

---

### STORY-130-003: The Extractor -- `text_processor.py` (5 pts, P1)

**As a** news pipeline
**I want** a TextProcessor that extracts clean text from raw HTML
**So that** articles are normalized for claim extraction

**New files:**
- `backend/engines/text_processor.py`
- `tests/test_text_processor.py`

**Reference code (DO NOT import):**
- `backend/engine_lib/engines/text_extractor_engine.py` -- trafilatura + newspaper4k, TEXT1/2/3

**Database interaction:**
- **Reads:** `news.raw_scrapes` WHERE `status = 'pending'` (`FOR UPDATE SKIP LOCKED`)
- **Writes:** `news.text_blobs` (TEXT1/2/3, TAGS, KVP, `extraction_method`, `extraction_version`)
- **Updates:** `news.raw_scrapes.status` -> `'done'` | `'error'`

**Text layers:**

| Layer | Column | Description |
|-------|--------|-------------|
| TEXT1 | `text1_raw` | Raw extracted text (whitespace preserved) |
| TEXT2 | `text2_html` | Cleaned HTML (article body only) |
| TEXT3 | `text3_dedup` | Deduplicated text (boilerplate removed -- LLM input) |
| TAGS | `tags` | Metadata tags JSONB (author, date, section) |
| KVP | `kvp` | Key-value pairs JSONB (title, og:image, description) |

**Extraction strategy:**
1. `trafilatura.extract()` for TEXT3 (best boilerplate removal)
2. `newspaper4k` `Article` for TEXT1 and metadata
3. `trafilatura` with `include_formatting=True` for TEXT2

**Acceptance Criteria:**
- [ ] Extends `Engine`, `name = "text_processor"`
- [ ] `FOR UPDATE SKIP LOCKED` for concurrent safety
- [ ] `trafilatura` primary, `newspaper4k` fallback
- [ ] Extracts all 5 layers: TEXT1, TEXT2, TEXT3, TAGS, KVP
- [ ] Stores `extraction_method` and `extraction_version` for provenance
- [ ] Handles empty/unparseable HTML gracefully
- [ ] CLI: `python -m backend.engines.text_processor --workers 3`
- [ ] 10+ tests, sample HTML fixtures

---

### STORY-130-004: The Judge -- `claims_judge.py` (6 pts, P0)

**As a** epistemic system
**I want** a ClaimsJudge that produces Frankfurtian bullshit scores
**So that** every claim has a rigorous, non-partisan epistemic quality score

**New files:**
- `backend/engines/claims_judge.py`
- `tests/test_claims_judge.py`
- `docs/specs/epistemic_scoring_v1.md`

**Reference code (DO NOT import for production use):**
- `backend/engine_lib/engines/claims_engine.py` -- REAL Anthropic API integration, 3-phase pipeline

**Database interaction:**
- **Reads:** `news.text_blobs` WHERE `status = 'pending'` (`FOR UPDATE SKIP LOCKED`)
- **Writes:**
  - `news.claims` (claim_text, claim_index, claim_type, source_role, speaker, evidence_fragments)
  - `news.claim_scores` (bullshit_score, component_scores JSONB, evidence JSONB, score_explanation)
  - `news.subclaims` (subclaim_type, subclaim_text, ambiguity_flags, verification_category)
- **Updates:** `news.text_blobs.status` -> `'done'` | `'error'`

**Three-phase pipeline:**

```
Phase 1: EXTRACT CLAIMS
  Input: news.text_blobs.text3_dedup
  Output: list[Claim] -> news.claims

Phase 2: SCORE CLAIMS (Frankfurtian)
  Input: list[claim_text]
  Output: list[ClaimScore] -> news.claim_scores
  Scoring: 6-dimension weighted average (see ADR-130-002)

Phase 3: DECOMPOSE SUBCLAIMS
  Input: each claim_text
  Output: list[Subclaim] -> news.subclaims
```

**Judge Prompt (v2-frankfurtian) -- Core excerpt:**

```
SYSTEM: You are an epistemic auditor. Judge Signal vs. Noise.
Do NOT judge Right vs. Left.

Does this claim have specific, falsifiable evidence?
Or is it epistemic void?

Score 6 dimensions (each 0.0-1.0):
1. FALSIFIABILITY -- can it be tested?
2. SPECIFICITY -- does it cite data?
3. SOURCE_ATTRIBUTION -- is the source named?
4. HEDGING_HONESTY -- does it acknowledge uncertainty?
5. EMOTIONAL_LOADING -- does it bypass reason?
6. INTERNAL_CONSISTENCY -- does it contradict itself?

bullshit_score = 0.25*F + 0.20*S + 0.20*SA + 0.15*HH + 0.10*EL + 0.10*IC
```

**Implementation:**

```python
class ClaimsJudge(Engine):
    """Frankfurtian epistemic auditor for news claims.

    Three-phase pipeline:
    1. _extract_claims(text3_dedup) -> list[Claim]
    2. _score_claims(claims) -> list[ClaimScore]
    3. _decompose_subclaims(claims) -> list[Subclaim]
    """
    name = "claims_judge"
    llm_model: str = "claude-sonnet-4-20250514"
    prompt_version: str = "v2-frankfurtian"

    SCORING_WEIGHTS = {
        "falsifiability": 0.25,
        "specificity": 0.20,
        "source_attribution": 0.20,
        "hedging_honesty": 0.15,
        "emotional_loading": 0.10,
        "internal_consistency": 0.10,
    }
```

**Acceptance Criteria:**
- [ ] Extends `Engine`, `name = "claims_judge"`
- [ ] `FOR UPDATE SKIP LOCKED` for concurrent safety
- [ ] Three-phase pipeline: extract -> score -> decompose
- [ ] Anthropic API for all LLM calls
- [ ] Frankfurtian scoring prompt v2 with 6 dimensions
- [ ] `bullshit_score` is weighted average per ADR-130-002
- [ ] `component_scores` JSONB contains all 6 dimension scores
- [ ] Falls back to mock when `ANTHROPIC_API_KEY` not set
- [ ] Writes to `news.claims`, `news.claim_scores`, `news.subclaims`
- [ ] CLI: `python -m backend.engines.claims_judge --workers 2`
- [ ] 12+ tests, mock Anthropic responses

---

## Execution Strategy

```
Batch 0 (Independent, parallel):
  STORY-130-001 (5pts) -- FeedManager (news.sources -> site_scrape_urls)
  STORY-130-004 (6pts) -- ClaimsJudge (text_blobs -> claims/scores)

Batch 1 (After 001 produces rows):
  STORY-130-002 (5pts) -- ScrapeWorker (site_scrape_urls -> raw_scrapes)

Batch 2 (After 002 produces rows):
  STORY-130-003 (5pts) -- TextProcessor (raw_scrapes -> text_blobs)
```

---

## Quality Gates

| Gate | Criteria |
|------|----------|
| Ruff lint | 0 errors on all new/modified files |
| mypy | 0 errors on all new/modified files |
| pytest | All tests pass |
| Test count | >= 42 new tests across 4 stories |
| Type hints | All new functions fully typed |
| No new migrations | Existing `news.*` schema only |
| No deprecated imports | Zero imports from `backend/engine_lib/` |
| Engine registration | All 4 engines importable from `backend.engines` |
| local_ci.py | All jobs pass |

---

## File Inventory

### New Files (9)

| File | Story | Purpose |
|------|-------|---------|
| `backend/engines/feed_manager.py` | 001 | RSS poller -> site_scrape_urls |
| `backend/engines/scrape_worker.py` | 002 | URL fetcher -> raw_scrapes |
| `backend/engines/text_processor.py` | 003 | HTML parser -> text_blobs |
| `backend/engines/claims_judge.py` | 004 | LLM epistemic auditor -> claims + scores |
| `tests/test_feed_manager.py` | 001 | FeedManager tests |
| `tests/test_scrape_worker.py` | 002 | ScrapeWorker tests |
| `tests/test_text_processor.py` | 003 | TextProcessor tests |
| `tests/test_claims_judge.py` | 004 | ClaimsJudge tests |
| `docs/specs/epistemic_scoring_v1.md` | 004 | Frankfurtian scoring spec |

### Modified Files (1)

| File | Story | Change |
|------|-------|--------|
| `backend/engines/__init__.py` | ALL | Export all 4 engines |

---

## Technical Dependencies

| Component | Location | Status |
|-----------|----------|--------|
| `Engine` base class | `backend/engines/base.py` | EXISTS |
| `news.sources` table | `news` database | EXISTS (source_id, code, feed_url, is_active) |
| `news.site_scrape_urls` | `alembic_news 001` | EXISTS (source_id, code, url, status) |
| `news.raw_scrapes` | `alembic_news 001` | EXISTS (site_scrape_url_id, scraped, status) |
| `news.text_blobs` | `alembic_news 001` | EXISTS (text1/2/3, tags, kvp, status) |
| `news.claims` | `alembic_news 001` | EXISTS (claim_text, claim_type, speaker) |
| `news.claim_scores` | `alembic_news 001` | EXISTS (bullshit_score, component_scores) |
| `news.subclaims` | `alembic_news 001` | EXISTS (subclaim_text, verification_category) |
| `feedparser` | pyproject.toml | EXISTS |
| `trafilatura` | pyproject.toml | EXISTS |
| `newspaper4k` | pyproject.toml | EXISTS |
| `aiohttp` | pyproject.toml | EXISTS (>=3.9.0) |
| `asyncpg` | pyproject.toml | EXISTS |
| `anthropic` | pyproject.toml | EXISTS (>=0.18.0) |

---

## Risk Register

| Risk | Likelihood | Impact | Mitigation |
|------|-----------|--------|------------|
| `news.sources` PK type mismatch with `site_scrape_urls.source_id` | High | Medium | Investigate before coding: sources uses UUID, site_scrape_urls uses BIGINT. May need cast or adapter. |
| RSS feeds return 403/timeout | Medium | Low | Per-feed error handling, log and continue |
| Anthropic API rate limits | Medium | Medium | batch_size=5, exponential backoff |
| trafilatura fails on JS-heavy sites | Medium | Low | newspaper4k fallback, log extraction_method |
| Large HTML pages (>5MB) | Low | Medium | Truncate before storage |
| Prompt version drift | Low | Low | `prompt_version` stored in every row |
| `feedparser`/`trafilatura`/`newspaper4k` missing from requirements.txt | High | Medium | Only in pyproject.toml mypy overrides -- verify installed before sprint starts |

---

## Points Summary

| Story | Points | Complexity |
|-------|--------|------------|
| STORY-130-001 (The Feeder) | 5 | Medium |
| STORY-130-002 (The Scraper) | 5 | Medium |
| STORY-130-003 (The Extractor) | 5 | Medium |
| STORY-130-004 (The Judge) | 6 | Medium-High |
| **Total** | **21** | |

---

## Verification Checklist

1. `python scripts/local_ci.py` -- all jobs pass
2. Engine imports:
   ```python
   from backend.engines.feed_manager import FeedManager
   from backend.engines.scrape_worker import ScrapeWorker
   from backend.engines.text_processor import TextProcessor
   from backend.engines.claims_judge import ClaimsJudge
   ```
3. Run tests:
   ```bash
   pytest tests/test_feed_manager.py tests/test_scrape_worker.py tests/test_text_processor.py tests/test_claims_judge.py -v
   ```
4. Integration smoke test:
   ```bash
   python -m backend.engines.feed_manager --once
   python -m backend.engines.scrape_worker --once
   python -m backend.engines.text_processor --once
   python -m backend.engines.claims_judge --once
   psql -U postgres -d news -c "SELECT * FROM news.pipeline_counts;"
   ```
5. No deprecated imports:
   ```bash
   grep -r "from backend.engine_lib" backend/engines/feed_manager.py backend/engines/scrape_worker.py backend/engines/text_processor.py backend/engines/claims_judge.py
   # 0 matches
   ```

---

## References

- News Engine Spec: `.anomalon/engines/news_engine_spec.md`
- News & Monetization: `.anomalon/engines/news_and_monetization.md`
- Engine Base: `backend/engines/base.py`
- Claims Engine (reference): `backend/engine_lib/engines/claims_engine.py`
- Scraper Engine (reference): `backend/engine_lib/engines/scraper_engine.py`
- Text Extractor (reference): `backend/engine_lib/engines/text_extractor_engine.py`
- News DB Migrations: `alembic_news/versions/001-006`
- Pipeline CLI (reference): `cli/news_pipeline.py`
- Epistemic Scoring Spec: `docs/specs/epistemic_scoring_v1.md`
- Reconnaissance Report: `.anomalon/sprints/130/news_architect_findings.md`
