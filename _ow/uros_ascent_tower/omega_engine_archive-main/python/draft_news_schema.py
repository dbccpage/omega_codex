"""DRAFT: News Engine Schema for Sprint 131 -- Sentinel News Pipeline

THIS IS A DRAFT MIGRATION -- DO NOT APPLY WITHOUT REVIEW

Revision ID: 131_001_news_engine_schema
Revises: TBD (depends on current head of alembic_sdlc)
Create Date: 2026-02-07

DESIGN DECISIONS:
=================

1. SCHEMA CHOICE: `sentinel` schema in `sdlc` database
   - Rationale: The News Engine is part of the Sentinel verification layer.
   - It extends the existing sentinel.observations infrastructure.
   - The existing `news` database has a different ingestion pipeline (site_scrape_urls,
     raw_scrapes, text_blobs, claims). This schema focuses on LIE DETECTION and
     symmetry-breaking metrics, not raw ingestion.
   - If ingestion is needed, the `news.claims` table should be treated as upstream
     and linked via news_item_id or url.

2. UUID PRIMARY KEYS
   - All tables use UUID PKs with server-side gen_random_uuid().
   - Consistent with sentinel.blobs, symmetry.minds patterns.
   - Enables distributed generation without coordination.

3. EMBEDDING DIMENSION: 1536
   - Matches OpenAI text-embedding-3-small (used in news.propositions).
   - Also compatible with Voyage AI.
   - Could be changed to 384 if using all-MiniLM-L6-v2 (SBE pattern).

4. STATUS STATE MACHINE
   - news_items.status: 'ingested' -> 'processing' -> 'analyzed' -> 'flagged' -> 'archived'
   - Mirrors the news.raw_scrapes and news.text_blobs patterns.

5. PROVENANCE HASH
   - SHA-256 hash of original content for tamper detection.
   - Allows verification that content hasn't been modified post-ingestion.

6. CLAIM VERIFICATION
   - verified_status: 'unverified', 'verified_true', 'verified_false', 'disputed', 'unfalsifiable'
   - This is a human/agent verification layer on top of LLM extraction.

7. SYMMETRY METRICS
   - Stores SBE-derived metrics per claim and news item.
   - Ties into the symmetry.symmetry_breaks pattern but for NEWS domain.
   - model_version tracks which SBE model produced the metrics.

8. SOURCE REGISTRY
   - Tracks source credibility over time (running average).
   - url_pattern uses regex for matching URLs to sources.
   - crawl_frequency_minutes enables scheduled re-crawling.

TABLES:
=======
- sentinel.news_items       -- Core news article storage with embeddings
- sentinel.claims           -- Extracted falsifiable assertions
- sentinel.symmetry_metrics -- SBE analysis results per claim
- sentinel.source_registry  -- News source reliability tracking

INDEXES:
========
- Composite indexes for common query patterns (source+status, published_at ranges)
- HNSW index for embedding similarity search (cosine distance)
- Partial indexes for pending/active items

DEPENDENCIES:
=============
- pgvector extension (checked via CREATE EXTENSION IF NOT EXISTS)
- Existing sentinel schema (from migration 067_sentinel_schema)

"""

from typing import Sequence, Union

from alembic import op

# revision identifiers, used by Alembic.
revision: str = "131_001_news_engine_schema"
down_revision: Union[str, None] = "TBD"  # Set to current head when applying
branch_labels: Union[str, Sequence[str], None] = None
depends_on: Union[str, Sequence[str], None] = None


# =============================================================================
# CONFIGURATION CONSTANTS
# =============================================================================

EMBEDDING_DIMENSION = 1536  # OpenAI text-embedding-3-small compatible
# Alternative: 384 for all-MiniLM-L6-v2 (SBE pattern)

# Status enums (implemented as CHECK constraints)
NEWS_ITEM_STATUSES = ('ingested', 'processing', 'analyzed', 'flagged', 'archived')
SOURCE_TYPES = ('rss', 'firecrawl', 'twitter', 'telegram', 'manual')
CLAIM_TYPES = ('factual', 'statistical', 'causal', 'predictive', 'attribution')
VERIFIED_STATUSES = ('unverified', 'verified_true', 'verified_false', 'disputed', 'unfalsifiable')


def upgrade() -> None:
    """Create News Engine schema and tables in sentinel schema.

    DRAFT: Review and test before applying.
    """
    # ========================================
    # 0. Prerequisites: pgvector extension
    # ========================================
    # Note: Extension must be created by superuser or extension owner.
    # The news database already has this from migration 005_relations_embeddings.
    # For sdlc database, we need to ensure it exists.
    op.execute("CREATE EXTENSION IF NOT EXISTS vector")

    op.execute("""
        COMMENT ON EXTENSION vector IS
        'pgvector extension for vector similarity search (Sprint 131 News Engine)'
    """)

    # Ensure sentinel schema exists (should exist from 067_sentinel_schema)
    op.execute("CREATE SCHEMA IF NOT EXISTS sentinel")

    # ========================================
    # 1. sentinel.source_registry
    # ========================================
    # Source registry must be created first (referenced by news_items)
    op.execute(f"""
        CREATE TABLE sentinel.source_registry (
            id UUID PRIMARY KEY DEFAULT gen_random_uuid(),

            -- Identity
            name TEXT NOT NULL UNIQUE,
            url_pattern TEXT,  -- Regex for matching URLs to this source

            -- Classification
            source_type TEXT NOT NULL DEFAULT 'manual'
                CHECK (source_type IN {SOURCE_TYPES}),

            -- Credibility tracking (running average)
            credibility_score FLOAT DEFAULT 0.5
                CHECK (credibility_score >= 0.0 AND credibility_score <= 1.0),
            total_claims_checked INTEGER DEFAULT 0
                CHECK (total_claims_checked >= 0),
            false_claims_count INTEGER DEFAULT 0
                CHECK (false_claims_count >= 0),

            -- Crawl scheduling
            last_crawled_at TIMESTAMPTZ,
            crawl_frequency_minutes INTEGER DEFAULT 60
                CHECK (crawl_frequency_minutes > 0),

            -- Lifecycle
            is_active BOOLEAN DEFAULT TRUE NOT NULL,

            -- Extensibility
            metadata JSONB,

            -- Audit
            created_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
            updated_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
        )
    """)

    op.execute("""
        CREATE INDEX idx_source_registry_active
        ON sentinel.source_registry(is_active)
        WHERE is_active = TRUE
    """)

    op.execute("""
        CREATE INDEX idx_source_registry_source_type
        ON sentinel.source_registry(source_type)
    """)

    op.execute("""
        CREATE INDEX idx_source_registry_credibility
        ON sentinel.source_registry(credibility_score DESC)
    """)

    op.execute("""
        COMMENT ON TABLE sentinel.source_registry IS
        'News source reliability tracking with running credibility scores (Sprint 131)'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.source_registry.url_pattern IS
        'Regex pattern for matching URLs to this source (e.g., "^https://bbc\\.com/.*")'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.source_registry.credibility_score IS
        'Running average credibility score: 1 - (false_claims_count / total_claims_checked)'
    """)

    # ========================================
    # 2. sentinel.news_items
    # ========================================
    op.execute(f"""
        CREATE TABLE sentinel.news_items (
            id UUID PRIMARY KEY DEFAULT gen_random_uuid(),

            -- Source identification (unique by URL)
            url TEXT NOT NULL UNIQUE,
            url_hash TEXT NOT NULL,  -- SHA-256 for fast dedup lookups

            -- Content
            title TEXT,
            content TEXT,
            summary TEXT,  -- AI-generated summary

            -- Source metadata
            source_name TEXT,  -- e.g., "BBC", "RT", "Telegram/@channel"
            source_type TEXT DEFAULT 'manual'
                CHECK (source_type IN {SOURCE_TYPES}),
            source_registry_id UUID REFERENCES sentinel.source_registry(id) ON DELETE SET NULL,
            source_credibility_score FLOAT
                CHECK (source_credibility_score IS NULL OR
                       (source_credibility_score >= 0.0 AND source_credibility_score <= 1.0)),

            -- Semantic search
            embedding vector({EMBEDDING_DIMENSION}),

            -- Integrity verification
            provenance_hash TEXT,  -- SHA-256 of original content for tamper detection

            -- Localization
            language TEXT DEFAULT 'en',  -- ISO 639-1 language code

            -- Timestamps
            published_at TIMESTAMPTZ,  -- When the article was published
            ingested_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
            processed_at TIMESTAMPTZ,  -- When claims were extracted

            -- Pipeline status
            status TEXT NOT NULL DEFAULT 'ingested'
                CHECK (status IN {NEWS_ITEM_STATUSES})
        )
    """)

    # Primary lookup indexes
    op.execute("""
        CREATE INDEX idx_news_items_url_hash
        ON sentinel.news_items(url_hash)
    """)

    op.execute("""
        CREATE INDEX idx_news_items_published_at
        ON sentinel.news_items(published_at DESC NULLS LAST)
    """)

    op.execute("""
        CREATE INDEX idx_news_items_source_name
        ON sentinel.news_items(source_name)
    """)

    op.execute("""
        CREATE INDEX idx_news_items_status
        ON sentinel.news_items(status)
    """)

    # Composite index for common query: pending items by source
    op.execute("""
        CREATE INDEX idx_news_items_source_status
        ON sentinel.news_items(source_name, status)
    """)

    # Partial index for items awaiting processing
    op.execute("""
        CREATE INDEX idx_news_items_pending
        ON sentinel.news_items(ingested_at)
        WHERE status = 'ingested'
    """)

    # HNSW index for semantic similarity search
    op.execute("""
        CREATE INDEX idx_news_items_embedding
        ON sentinel.news_items
        USING hnsw (embedding vector_cosine_ops)
        WITH (m = 16, ef_construction = 64)
    """)

    op.execute("""
        COMMENT ON TABLE sentinel.news_items IS
        'Core news article storage with embeddings for the News Engine (Sprint 131)'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.news_items.url_hash IS
        'SHA-256 hash of URL for fast deduplication lookups'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.news_items.provenance_hash IS
        'SHA-256 hash of original content for tamper detection'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.news_items.embedding IS
        'OpenAI text-embedding-3-small vector (1536 dims) for semantic similarity search'
    """)

    # ========================================
    # 3. sentinel.claims
    # ========================================
    op.execute(f"""
        CREATE TABLE sentinel.claims (
            id UUID PRIMARY KEY DEFAULT gen_random_uuid(),

            -- Parent news item
            news_item_id UUID NOT NULL
                REFERENCES sentinel.news_items(id) ON DELETE CASCADE,

            -- Claim content
            claim_text TEXT NOT NULL,
            claim_type TEXT DEFAULT 'factual'
                CHECK (claim_type IN {CLAIM_TYPES}),

            -- Extraction confidence (from LLM)
            confidence FLOAT DEFAULT 0.5
                CHECK (confidence >= 0.0 AND confidence <= 1.0),

            -- Semantic search (for finding contradicting claims)
            embedding vector({EMBEDDING_DIMENSION}),

            -- Verification status (human or agent verified)
            verified_status TEXT DEFAULT 'unverified'
                CHECK (verified_status IN {VERIFIED_STATUSES}),
            verification_source TEXT,  -- Who/what verified this claim
            verified_at TIMESTAMPTZ,

            -- Audit
            created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
        )
    """)

    op.execute("""
        CREATE INDEX idx_claims_news_item_id
        ON sentinel.claims(news_item_id)
    """)

    op.execute("""
        CREATE INDEX idx_claims_claim_type
        ON sentinel.claims(claim_type)
    """)

    op.execute("""
        CREATE INDEX idx_claims_verified_status
        ON sentinel.claims(verified_status)
    """)

    # Partial index for unverified claims (priority for processing)
    op.execute("""
        CREATE INDEX idx_claims_unverified
        ON sentinel.claims(created_at)
        WHERE verified_status = 'unverified'
    """)

    # HNSW index for finding contradicting claims
    op.execute("""
        CREATE INDEX idx_claims_embedding
        ON sentinel.claims
        USING hnsw (embedding vector_cosine_ops)
        WITH (m = 16, ef_construction = 64)
    """)

    op.execute("""
        COMMENT ON TABLE sentinel.claims IS
        'Extracted falsifiable assertions from news items (Sprint 131)'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.claims.claim_type IS
        'Classification: factual, statistical, causal, predictive, attribution'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.claims.verified_status IS
        'Human/agent verification: unverified, verified_true, verified_false, disputed, unfalsifiable'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.claims.embedding IS
        'OpenAI text-embedding-3-small vector for finding contradicting claims'
    """)

    # ========================================
    # 4. sentinel.symmetry_metrics
    # ========================================
    # Links to both claims and news_items for flexibility.
    # A metric row can exist for:
    # - A specific claim (claim_id NOT NULL)
    # - A whole news item aggregate (claim_id NULL, news_item_id NOT NULL)
    op.execute("""
        CREATE TABLE sentinel.symmetry_metrics (
            id UUID PRIMARY KEY DEFAULT gen_random_uuid(),

            -- Parent references (at least one must be set)
            claim_id UUID REFERENCES sentinel.claims(id) ON DELETE CASCADE,
            news_item_id UUID REFERENCES sentinel.news_items(id) ON DELETE CASCADE,

            -- SBE Metrics (from sbe_core.md)
            stabilizer_entropy FLOAT,  -- Measure of narrative stability (H(Q))
            magic_gap_score FLOAT,     -- Nonstabilizerness metric (M_gap = M_intrinsic - M_extrinsic)
            phase_angle FLOAT,         -- Position on Bloch sphere [0, 2*pi]
            coherence_score FLOAT      -- Internal logical consistency [0, 1]
                CHECK (coherence_score IS NULL OR
                       (coherence_score >= 0.0 AND coherence_score <= 1.0)),

            -- Cross-source analysis
            cross_source_variance FLOAT,  -- How much sources disagree on this claim
            temporal_drift FLOAT,         -- Narrative shift over time

            -- Provenance
            calculated_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
            model_version TEXT NOT NULL DEFAULT 'sbe-v1',  -- Which SBE model version

            -- Ensure at least one parent is set
            CONSTRAINT ck_symmetry_metrics_parent
                CHECK (claim_id IS NOT NULL OR news_item_id IS NOT NULL)
        )
    """)

    op.execute("""
        CREATE INDEX idx_symmetry_metrics_claim_id
        ON sentinel.symmetry_metrics(claim_id)
        WHERE claim_id IS NOT NULL
    """)

    op.execute("""
        CREATE INDEX idx_symmetry_metrics_news_item_id
        ON sentinel.symmetry_metrics(news_item_id)
        WHERE news_item_id IS NOT NULL
    """)

    op.execute("""
        CREATE INDEX idx_symmetry_metrics_calculated_at
        ON sentinel.symmetry_metrics(calculated_at DESC)
    """)

    op.execute("""
        CREATE INDEX idx_symmetry_metrics_model_version
        ON sentinel.symmetry_metrics(model_version)
    """)

    # Index for finding high magic gap (potential lies)
    op.execute("""
        CREATE INDEX idx_symmetry_metrics_magic_gap
        ON sentinel.symmetry_metrics(magic_gap_score DESC NULLS LAST)
        WHERE magic_gap_score > 0
    """)

    op.execute("""
        COMMENT ON TABLE sentinel.symmetry_metrics IS
        'Symmetry-breaking analysis results from the SBE (Sprint 131)'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.stabilizer_entropy IS
        'Shannon entropy of cognitive state: H = -sum(p_i * log2(p_i)). Higher = more stable.'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.magic_gap_score IS
        'M_gap = M_intrinsic - M_extrinsic. Positive = fabrication detected (Magic State).'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.phase_angle IS
        'Position on Bloch sphere. Adversarial phase shifts indicate manipulation.'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.coherence_score IS
        'Internal logical consistency. Score < 0.3 triggers coherence_collapse detection.'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.cross_source_variance IS
        'Variance in claims across different sources. High variance = disputed narrative.'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.temporal_drift IS
        'Change in narrative over time. High drift = story manipulation or correction.'
    """)

    # ========================================
    # 5. Monitoring Views (Optional)
    # ========================================
    op.execute("""
        CREATE VIEW sentinel.news_pipeline_status AS
        SELECT
            (SELECT count(*) FROM sentinel.news_items WHERE status = 'ingested') AS pending_ingestion,
            (SELECT count(*) FROM sentinel.news_items WHERE status = 'processing') AS processing,
            (SELECT count(*) FROM sentinel.news_items WHERE status = 'analyzed') AS analyzed,
            (SELECT count(*) FROM sentinel.news_items WHERE status = 'flagged') AS flagged,
            (SELECT count(*) FROM sentinel.news_items WHERE status = 'archived') AS archived,
            (SELECT count(*) FROM sentinel.claims WHERE verified_status = 'unverified') AS unverified_claims,
            (SELECT count(*) FROM sentinel.claims WHERE verified_status = 'verified_false') AS false_claims,
            (SELECT count(*) FROM sentinel.symmetry_metrics WHERE magic_gap_score > 0) AS potential_fabrications
    """)

    op.execute("""
        COMMENT ON VIEW sentinel.news_pipeline_status IS
        'Real-time status of the News Engine pipeline (Sprint 131)'
    """)

    op.execute("""
        CREATE VIEW sentinel.source_credibility_report AS
        SELECT
            sr.name,
            sr.source_type,
            sr.credibility_score,
            sr.total_claims_checked,
            sr.false_claims_count,
            COUNT(DISTINCT ni.id) AS news_items_count,
            COUNT(DISTINCT c.id) AS claims_count,
            AVG(sm.magic_gap_score) AS avg_magic_gap
        FROM sentinel.source_registry sr
        LEFT JOIN sentinel.news_items ni ON ni.source_registry_id = sr.id
        LEFT JOIN sentinel.claims c ON c.news_item_id = ni.id
        LEFT JOIN sentinel.symmetry_metrics sm ON sm.claim_id = c.id
        WHERE sr.is_active = TRUE
        GROUP BY sr.id, sr.name, sr.source_type, sr.credibility_score,
                 sr.total_claims_checked, sr.false_claims_count
        ORDER BY sr.credibility_score DESC
    """)

    op.execute("""
        COMMENT ON VIEW sentinel.source_credibility_report IS
        'Aggregated credibility metrics per news source (Sprint 131)'
    """)


def downgrade() -> None:
    """Drop News Engine schema components.

    WARNING: This will destroy all news engine data.
    """
    # Drop views first
    op.execute("DROP VIEW IF EXISTS sentinel.source_credibility_report")
    op.execute("DROP VIEW IF EXISTS sentinel.news_pipeline_status")

    # Drop tables in reverse dependency order
    op.execute("DROP TABLE IF EXISTS sentinel.symmetry_metrics CASCADE")
    op.execute("DROP TABLE IF EXISTS sentinel.claims CASCADE")
    op.execute("DROP TABLE IF EXISTS sentinel.news_items CASCADE")
    op.execute("DROP TABLE IF EXISTS sentinel.source_registry CASCADE")

    # Note: We do NOT drop the sentinel schema or pgvector extension
    # as they may be used by other tables (sentinel.observations, etc.)


# =============================================================================
# SEED DATA (Optional - uncomment if desired)
# =============================================================================
#
# def seed_default_sources():
#     """Seed some known news sources with initial credibility estimates."""
#     sources = [
#         ("BBC", "^https://www\\.bbc\\.(com|co\\.uk)/.*", "rss", 0.85),
#         ("Reuters", "^https://www\\.reuters\\.com/.*", "rss", 0.90),
#         ("AP News", "^https://apnews\\.com/.*", "rss", 0.88),
#         ("RT", "^https://www\\.rt\\.com/.*", "rss", 0.35),
#         ("Telegram", "^https://t\\.me/.*", "telegram", 0.40),
#     ]
#     for name, pattern, stype, score in sources:
#         op.execute(f"""
#             INSERT INTO sentinel.source_registry (name, url_pattern, source_type, credibility_score)
#             VALUES ('{name}', '{pattern}', '{stype}', {score})
#             ON CONFLICT (name) DO NOTHING
#         """)
