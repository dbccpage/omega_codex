"""News source management API endpoints.

Provides CRUD operations for managing news sources in the NEWS database.
"""

import logging
import threading
from collections.abc import Generator
from typing import Any, Optional
from uuid import UUID, uuid4

from fastapi import APIRouter, Depends, HTTPException, Query
from sqlalchemy import create_engine, text
from sqlalchemy.orm import Session, sessionmaker

from anomalon_kernel.application.services.news.schemas import (
    ClaimResponse,
    ClaimScoreResponse,
    PipelineStatusResponse,
    QuoteMentionListResponse,
    QuoteMentionWithSpeaker,
    SeedURLRequest,
    SeedURLResponse,
    SimilaritySearchResponse,
    SimilarPropositionResponse,
    SourceCreate,
    SourceListResponse,
    SourceResponse,
    SourceUpdate,
    SubclaimResponse,
    TextBlobDetailResponse,
    TextBlobListResponse,
    TextBlobResponse,
)
from anomalon_kernel.infrastructure.settings import get_settings

log = logging.getLogger(__name__)

router = APIRouter(prefix="/api/news", tags=["news"])


# Database connection for NEWS database (sources and pipeline)
# Engine created once at module level to avoid connection pool exhaustion
# Thread-safe singleton pattern with double-checked locking
_news_engine = None
_news_session_factory = None
_news_engine_lock = threading.Lock()
_news_session_lock = threading.Lock()


def get_news_engine():
    """Get SQLAlchemy engine for NEWS database (thread-safe singleton)."""
    global _news_engine
    if _news_engine is None:
        with _news_engine_lock:
            # Double-check after acquiring lock
            if _news_engine is None:
                settings = get_settings()
                _news_engine = create_engine(
                    settings.news_database_url,
                    echo=settings.debug,
                    pool_pre_ping=True,
                    pool_size=5,
                    max_overflow=10,
                )
    return _news_engine


def get_news_session() -> Generator[Session, None, None]:
    """Get database session for NEWS database (thread-safe singleton factory)."""
    global _news_session_factory
    if _news_session_factory is None:
        with _news_session_lock:
            # Double-check after acquiring lock
            if _news_session_factory is None:
                engine = get_news_engine()
                _news_session_factory = sessionmaker(autocommit=False, autoflush=False, bind=engine)
    db = _news_session_factory()
    try:
        yield db
    finally:
        db.close()


# === Source CRUD Endpoints ===


@router.post("/sources", response_model=SourceResponse, status_code=201)
async def create_source(
    source: SourceCreate,
    db: Session = Depends(get_news_session),
):
    """Create a new news source.

    Args:
        source: Source data including name, code, tier, and optional fields.

    Returns:
        Created source with generated UUID.

    Raises:
        HTTPException: 409 if source with same name or code already exists.
    """
    source_id = uuid4()

    try:
        db.execute(
            text("""
                INSERT INTO news.sources (
                    source_id, name, code, tier, language, country,
                    feed_url, api_endpoint, is_adversarial, is_active
                ) VALUES (
                    :source_id, :name, :code, :tier, :language, :country,
                    :feed_url, :api_endpoint, :is_adversarial, :is_active
                )
            """),
            {
                "source_id": source_id,
                "name": source.name,
                "code": source.code,
                "tier": source.tier,
                "language": source.language,
                "country": source.country,
                "feed_url": source.feed_url,
                "api_endpoint": source.api_endpoint,
                "is_adversarial": source.is_adversarial,
                "is_active": source.is_active,
            },
        )
        db.commit()
    except Exception as e:
        db.rollback()
        if "unique" in str(e).lower() or "duplicate" in str(e).lower():
            raise HTTPException(
                status_code=409,
                detail="Source with this name or code already exists",
            ) from e
        log.exception("Failed to create source")
        raise HTTPException(status_code=500, detail="Failed to create source") from e

    # Fetch the created source
    result = db.execute(
        text("SELECT * FROM news.sources WHERE source_id = :source_id"),
        {"source_id": source_id},
    )
    row = result.mappings().fetchone()

    return _row_to_source_response(row)


@router.get("/sources", response_model=SourceListResponse)
async def list_sources(
    tier: Optional[int] = Query(None, ge=1, le=4, description="Filter by tier"),
    language: Optional[str] = Query(None, max_length=10, description="Filter by language"),
    is_adversarial: Optional[bool] = Query(None, description="Filter adversarial sources"),
    is_active: Optional[bool] = Query(None, description="Filter active sources"),
    page: int = Query(1, ge=1, description="Page number"),
    page_size: int = Query(25, ge=1, le=100, description="Items per page"),
    db: Session = Depends(get_news_session),
):
    """List all news sources with optional filtering.

    Args:
        tier: Filter by reliability tier (1-4).
        language: Filter by ISO language code.
        is_adversarial: Filter adversarial sources.
        is_active: Filter active sources.
        page: Page number for pagination.
        page_size: Number of items per page.

    Returns:
        Paginated list of sources.
    """
    # Build WHERE clause with parameterized conditions
    conditions: list[str] = []
    params: dict[str, Any] = {}

    if tier is not None:
        conditions.append("tier = :tier")
        params["tier"] = tier
    if language is not None:
        conditions.append("language = :language")
        params["language"] = language
    if is_adversarial is not None:
        conditions.append("is_adversarial = :is_adversarial")
        params["is_adversarial"] = is_adversarial
    if is_active is not None:
        conditions.append("is_active = :is_active")
        params["is_active"] = is_active

    where_clause = " AND ".join(conditions) if conditions else "1=1"

    # Get total count - safe because where_clause only contains hardcoded conditions
    count_result = db.execute(
        text(f"SELECT COUNT(*) FROM news.sources WHERE {where_clause}"),
        params,
    )
    total: int = count_result.scalar() or 0

    # Get paginated results
    offset = (page - 1) * page_size
    params["limit"] = page_size
    params["offset"] = offset

    result = db.execute(
        text(f"""
            SELECT * FROM news.sources
            WHERE {where_clause}
            ORDER BY tier, name
            LIMIT :limit OFFSET :offset
        """),
        params,
    )
    rows = result.mappings().fetchall()

    return SourceListResponse(
        items=[_row_to_source_response(row) for row in rows],
        total=total,
        page=page,
        page_size=page_size,
    )


@router.get("/sources/{source_id}", response_model=SourceResponse)
async def get_source(
    source_id: UUID,
    db: Session = Depends(get_news_session),
):
    """Get a specific source by ID.

    Args:
        source_id: UUID of the source.

    Returns:
        Source details.

    Raises:
        HTTPException: 404 if source not found.
    """
    result = db.execute(
        text("SELECT * FROM news.sources WHERE source_id = :source_id"),
        {"source_id": source_id},
    )
    row = result.mappings().fetchone()

    if not row:
        raise HTTPException(status_code=404, detail="Source not found")

    return _row_to_source_response(row)


@router.patch("/sources/{source_id}", response_model=SourceResponse)
async def update_source(
    source_id: UUID,
    updates: SourceUpdate,
    db: Session = Depends(get_news_session),
):
    """Update a source's metadata.

    Args:
        source_id: UUID of the source to update.
        updates: Fields to update (only non-None values are applied).

    Returns:
        Updated source.

    Raises:
        HTTPException: 404 if source not found.
    """
    # Check source exists
    existing = db.execute(
        text("SELECT source_id FROM news.sources WHERE source_id = :source_id"),
        {"source_id": source_id},
    )
    if not existing.fetchone():
        raise HTTPException(status_code=404, detail="Source not found")

    # Whitelist of allowed column names for updates (must match SourceUpdate schema)
    ALLOWED_COLUMNS = {
        "name", "code", "tier", "language", "country",
        "feed_url", "api_endpoint", "is_adversarial", "is_active",
        "calibration_score", "contradiction_rate"
    }

    # Build UPDATE SET clause with whitelisted columns
    update_fields = []
    params = {"source_id": source_id}

    update_data = updates.model_dump(exclude_unset=True)
    for field, value in update_data.items():
        if value is not None:
            # Validate column name against whitelist to prevent SQL injection
            if field not in ALLOWED_COLUMNS:
                raise HTTPException(status_code=400, detail=f"Invalid field: {field}")
            update_fields.append(f"{field} = :{field}")
            params[field] = value

    if not update_fields:
        # No updates to apply, just return current state
        pass
    else:
        update_fields.append("updated_at = NOW()")
        set_clause = ", ".join(update_fields)

        try:
            db.execute(
                text(f"UPDATE news.sources SET {set_clause} WHERE source_id = :source_id"),
                params,
            )
            db.commit()
        except Exception as e:
            db.rollback()
            log.exception("Failed to update source")
            raise HTTPException(status_code=500, detail="Failed to update source") from e

    # Fetch updated source
    result = db.execute(
        text("SELECT * FROM news.sources WHERE source_id = :source_id"),
        {"source_id": source_id},
    )
    row = result.mappings().fetchone()

    return _row_to_source_response(row)


@router.delete("/sources/{source_id}", status_code=204)
async def delete_source(
    source_id: UUID,
    db: Session = Depends(get_news_session),
):
    """Soft delete a source (sets is_active=false).

    Args:
        source_id: UUID of the source to delete.

    Raises:
        HTTPException: 404 if source not found.
    """
    # Check source exists
    existing = db.execute(
        text("SELECT source_id FROM news.sources WHERE source_id = :source_id"),
        {"source_id": source_id},
    )
    if not existing.fetchone():
        raise HTTPException(status_code=404, detail="Source not found")

    try:
        db.execute(
            text("""
                UPDATE news.sources
                SET is_active = false, updated_at = NOW()
                WHERE source_id = :source_id
            """),
            {"source_id": source_id},
        )
        db.commit()
    except Exception as e:
        db.rollback()
        log.exception("Failed to delete source")
        raise HTTPException(status_code=500, detail="Failed to delete source") from e


# === Helper Functions ===


def _row_to_source_response(row) -> SourceResponse:
    """Convert database row to SourceResponse."""
    return SourceResponse(
        source_id=row["source_id"],
        name=row["name"],
        code=row["code"],
        tier=row["tier"],
        language=row["language"],
        country=row["country"],
        feed_url=row["feed_url"],
        api_endpoint=row["api_endpoint"],
        is_adversarial=row["is_adversarial"],
        is_active=row["is_active"],
        calibration_score=float(row["calibration_score"]) if row["calibration_score"] else 0.5,
        contradiction_rate=float(row["contradiction_rate"]) if row["contradiction_rate"] else 0.0,
        total_documents=row["total_documents"],
        last_ingested_at=row["last_ingested_at"],
        created_at=row["created_at"],
        updated_at=row["updated_at"],
    )


# === Pipeline Endpoints ===


@router.get("/pipeline/status", response_model=PipelineStatusResponse)
async def get_pipeline_status(
    db: Session = Depends(get_news_session),
):
    """Get pipeline health status.

    Returns counts for each stage of the pipeline from the
    news.pipeline_counts view.
    """
    try:
        result = db.execute(text("SELECT * FROM news.pipeline_counts"))
        row = result.mappings().fetchone()

        if not row:
            return PipelineStatusResponse()

        return PipelineStatusResponse(
            pending_scrapes=row.get("pending_scrapes", 0) or 0,
            scraping=row.get("scraping", 0) or 0,
            scraped=row.get("scraped", 0) or 0,
            scrape_errors=row.get("scrape_errors", 0) or 0,
            pending_raw=row.get("pending_raw", 0) or 0,
            raw_processing=row.get("raw_processing", 0) or 0,
            raw_done=row.get("raw_done", 0) or 0,
            raw_errors=row.get("raw_errors", 0) or 0,
            pending_texts=row.get("pending_texts", 0) or 0,
            text_processing=row.get("text_processing", 0) or 0,
            text_done=row.get("text_done", 0) or 0,
            text_errors=row.get("text_errors", 0) or 0,
            total_claims=row.get("total_claims", 0) or 0,
            total_scores=row.get("total_scores", 0) or 0,
            total_subclaims=row.get("total_subclaims", 0) or 0,
        )
    except Exception as e:
        log.exception("Failed to get pipeline status")
        raise HTTPException(status_code=500, detail=f"Failed to get pipeline status: {e}") from e


@router.get("/pipeline/text-blobs", response_model=TextBlobListResponse)
async def list_text_blobs(
    status: Optional[str] = Query(None, description="Filter by status (pending, processing, done, error)"),
    source_code: Optional[str] = Query(None, description="Filter by source code"),
    page: int = Query(1, ge=1, description="Page number"),
    page_size: int = Query(25, ge=1, le=100, description="Items per page"),
    db: Session = Depends(get_news_session),
):
    """List text blobs with optional filtering.

    Returns extracted text content with metadata for display in UI.
    """
    # Build WHERE clause with parameterized conditions (safe - only hardcoded SQL fragments)
    conditions: list[str] = []
    params: dict[str, Any] = {}

    if status:
        conditions.append("tb.status = :status")
        params["status"] = status
    if source_code:
        conditions.append("su.code = :source_code")
        params["source_code"] = source_code

    where_clause = " AND ".join(conditions) if conditions else "1=1"

    # Get total count
    count_result = db.execute(
        text(f"""
            SELECT COUNT(*)
            FROM news.text_blobs tb
            JOIN news.site_scrape_urls su ON tb.site_scrape_url_id = su.id
            WHERE {where_clause}
        """),
        params,
    )
    total: int = count_result.scalar() or 0

    # Get paginated results
    offset = (page - 1) * page_size
    params["limit"] = page_size
    params["offset"] = offset

    result = db.execute(
        text(f"""
            SELECT
                tb.id,
                tb.site_scrape_url_id,
                su.url,
                su.code as source_code,
                tb.tags->>'title' as title,
                LEFT(tb.text2_html, 500) as text_preview,
                LENGTH(tb.text2_html) as text_length,
                tb.tags->'authors' as authors_json,
                tb.kvp->>'publish_date' as publish_date,
                tb.tags->'keywords' as keywords_json,
                tb.status,
                tb.extraction_method,
                tb.created_at
            FROM news.text_blobs tb
            JOIN news.site_scrape_urls su ON tb.site_scrape_url_id = su.id
            WHERE {where_clause}
            ORDER BY tb.created_at DESC
            LIMIT :limit OFFSET :offset
        """),
        params,
    )
    rows = result.mappings().fetchall()

    items = []
    for row in rows:
        # Parse JSON arrays safely
        authors = []
        if row.get("authors_json"):
            try:
                import json

                authors = (
                    json.loads(row["authors_json"]) if isinstance(row["authors_json"], str) else row["authors_json"]
                )
            except (json.JSONDecodeError, TypeError):
                authors = []

        keywords = []
        if row.get("keywords_json"):
            try:
                import json

                keywords = (
                    json.loads(row["keywords_json"]) if isinstance(row["keywords_json"], str) else row["keywords_json"]
                )
            except (json.JSONDecodeError, TypeError):
                keywords = []

        items.append(
            TextBlobResponse(
                id=row["id"],
                site_scrape_url_id=row["site_scrape_url_id"],
                url=row["url"],
                source_code=row["source_code"],
                title=row.get("title") or "",
                text_preview=row.get("text_preview") or "",
                text_length=row.get("text_length") or 0,
                authors=authors if isinstance(authors, list) else [],
                publish_date=row.get("publish_date"),
                keywords=keywords if isinstance(keywords, list) else [],
                status=row["status"],
                extraction_method=row["extraction_method"],
                created_at=row["created_at"],
            )
        )

    return TextBlobListResponse(
        items=items,
        total=total,
        page=page,
        page_size=page_size,
    )


@router.post("/pipeline/seed", response_model=SeedURLResponse)
async def seed_urls(
    request: SeedURLRequest,
    db: Session = Depends(get_news_session),
):
    """Seed URLs into the scraping pipeline.

    Inserts URLs into news.site_scrape_urls with status='pending'.
    Duplicate URLs (same source_id + url) are skipped.

    Args:
        request: List of (source_code, url) tuples to seed.

    Returns:
        Count of seeded vs skipped URLs and any errors.
    """
    seeded = 0
    skipped = 0
    errors: list[str] = []

    # Cache for source code -> source_id lookup
    source_cache: dict[str, int] = {}

    for source_code, url in request.urls:
        try:
            # Lookup source_id
            if source_code not in source_cache:
                result = db.execute(
                    text("SELECT source_id FROM news.sources WHERE code = :code"),
                    {"code": source_code},
                )
                row = result.fetchone()
                if not row:
                    errors.append(f"Unknown source code: {source_code}")
                    continue
                source_cache[source_code] = row[0]

            source_id = source_cache[source_code]

            # Insert with ON CONFLICT DO NOTHING
            # Column uuid_source_id stores the source UUID (bound from source_id param)
            sql = """
                INSERT INTO news.site_scrape_urls (uuid_source_id, code, url, status, created_at)
                VALUES (:source_id, :code, :url, 'pending', NOW())
                ON CONFLICT (uuid_source_id, url) DO NOTHING
            """
            result = db.execute(
                text(sql),
                {"source_id": source_id, "code": source_code, "url": url},
            )

            # Check if row was inserted (rowcount = 1) or skipped (rowcount = 0)
            if result.rowcount > 0:  # type: ignore[attr-defined]
                seeded += 1
            else:
                skipped += 1

        except Exception as e:
            errors.append(f"Error seeding {url}: {e}")
            continue

    db.commit()

    return SeedURLResponse(
        seeded=seeded,
        skipped=len(request.urls) - seeded - len(errors),
        errors=errors,
    )


@router.get("/pipeline/text-blobs/{blob_id}", response_model=TextBlobDetailResponse)
async def get_text_blob_detail(
    blob_id: int,
    db: Session = Depends(get_news_session),
):
    """Get detailed text blob with full text and claims.

    Args:
        blob_id: ID of the text blob.

    Returns:
        Text blob with full text content and associated claims.

    Raises:
        HTTPException: 404 if text blob not found.
    """
    import json as json_module

    # Fetch text blob with URL info
    result = db.execute(
        text("""
            SELECT
                tb.id,
                tb.site_scrape_url_id,
                su.url,
                su.code as source_code,
                tb.tags->>'title' as title,
                tb.text1_html,
                tb.text2_html,
                tb.text3_html,
                LENGTH(COALESCE(tb.text2_html, '')) as text_length,
                tb.tags->'authors' as authors_json,
                tb.kvp->>'publish_date' as publish_date,
                tb.tags->'keywords' as keywords_json,
                tb.tags as tags,
                tb.kvp as kvp,
                tb.status,
                tb.extraction_method,
                tb.created_at
            FROM news.text_blobs tb
            JOIN news.site_scrape_urls su ON tb.site_scrape_url_id = su.id
            WHERE tb.id = :blob_id
        """),
        {"blob_id": blob_id},
    )
    row = result.mappings().fetchone()

    if not row:
        raise HTTPException(status_code=404, detail="Text blob not found")

    # Parse JSON arrays safely
    def parse_json_array(val):
        if not val:
            return []
        try:
            return json_module.loads(val) if isinstance(val, str) else val
        except (json_module.JSONDecodeError, TypeError):
            return []

    def parse_json_obj(val):
        if not val:
            return {}
        try:
            return json_module.loads(val) if isinstance(val, str) else dict(val)
        except (json_module.JSONDecodeError, TypeError):
            return {}

    # Fetch claims for this text blob
    claims_result = db.execute(
        text("""
            SELECT
                c.id,
                c.site_scrape_url_id,
                c.claim_text,
                c.claim_type,
                c.claim_index,
                c.speaker,
                c.source_role
            FROM news.claims c
            WHERE c.site_scrape_url_id = :url_id
            ORDER BY c.claim_index
        """),
        {"url_id": row["site_scrape_url_id"]},
    )
    claim_rows = claims_result.mappings().fetchall()

    claims = []
    for claim_row in claim_rows:
        # Fetch score for this claim
        score_result = db.execute(
            text("""
                SELECT
                    cs.id,
                    cs.claim_id,
                    cs.bullshit_score,
                    cs.component_scores,
                    cs.score_explanation
                FROM news.claim_scores cs
                WHERE cs.claim_id = :claim_id
            """),
            {"claim_id": claim_row["id"]},
        )
        score_row = score_result.mappings().fetchone()

        score = None
        if score_row:
            score = ClaimScoreResponse(
                id=score_row["id"],
                claim_id=score_row["claim_id"],
                bullshit_score=float(score_row["bullshit_score"]),
                component_scores=parse_json_obj(score_row["component_scores"]),
                score_explanation=score_row["score_explanation"],
            )

        # Fetch subclaims for this claim
        subclaims_result = db.execute(
            text("""
                SELECT
                    sc.id,
                    sc.claim_id,
                    sc.subclaim_text,
                    sc.subclaim_type,
                    sc.subclaim_index,
                    sc.verification_category,
                    sc.justification
                FROM news.subclaims sc
                WHERE sc.claim_id = :claim_id
                ORDER BY sc.subclaim_index
            """),
            {"claim_id": claim_row["id"]},
        )
        subclaim_rows = subclaims_result.mappings().fetchall()

        subclaims = [
            SubclaimResponse(
                id=sc["id"],
                claim_id=sc["claim_id"],
                subclaim_text=sc["subclaim_text"],
                subclaim_type=sc["subclaim_type"],
                subclaim_index=sc["subclaim_index"],
                verification_category=parse_json_array(sc["verification_category"]),
                justification=sc["justification"],
            )
            for sc in subclaim_rows
        ]

        claims.append(
            ClaimResponse(
                id=claim_row["id"],
                site_scrape_url_id=claim_row["site_scrape_url_id"],
                claim_text=claim_row["claim_text"],
                claim_type=claim_row["claim_type"],
                claim_index=claim_row["claim_index"],
                speaker=claim_row["speaker"],
                source_role=claim_row["source_role"],
                score=score,
                subclaims=subclaims,
            )
        )

    return TextBlobDetailResponse(
        id=row["id"],
        site_scrape_url_id=row["site_scrape_url_id"],
        url=row["url"],
        source_code=row["source_code"],
        title=row.get("title") or "",
        text1_html=row["text1_html"],
        text2_html=row["text2_html"],
        text3_html=row["text3_html"],
        text_length=row.get("text_length") or 0,
        authors=parse_json_array(row.get("authors_json")),
        publish_date=row.get("publish_date"),
        keywords=parse_json_array(row.get("keywords_json")),
        tags=parse_json_obj(row.get("tags")),
        kvp=parse_json_obj(row.get("kvp")),
        status=row["status"],
        extraction_method=row["extraction_method"],
        created_at=row["created_at"],
        claims=claims,
    )


# === Quote Endpoints ===


@router.get("/quotes", response_model=QuoteMentionListResponse)
async def list_quotes(
    quote_type: Optional[str] = Query(None, description="Filter by type (direct, indirect, paraphrase)"),
    page: int = Query(1, ge=1, description="Page number"),
    page_size: int = Query(25, ge=1, le=100, description="Items per page"),
    db: Session = Depends(get_news_session),
):
    """List all quote mentions with optional filtering.

    Args:
        quote_type: Filter by quote type (direct, indirect, paraphrase).
        page: Page number for pagination.
        page_size: Number of items per page.

    Returns:
        Paginated list of quote mentions with speaker info.
    """
    # Build WHERE clause with parameterized conditions (safe - only hardcoded SQL fragments)
    conditions: list[str] = []
    params: dict[str, Any] = {}

    if quote_type:
        conditions.append("q.quote_type = :quote_type")
        params["quote_type"] = quote_type

    where_clause = " AND ".join(conditions) if conditions else "1=1"

    # Get total count
    count_result = db.execute(
        text(f"SELECT COUNT(*) FROM news.quote_mentions q WHERE {where_clause}"),
        params,
    )
    total: int = count_result.scalar() or 0

    # Get paginated results with speaker info
    offset = (page - 1) * page_size
    params["limit"] = page_size
    params["offset"] = offset

    result = db.execute(
        text(f"""
            SELECT
                q.id,
                q.document_id,
                q.speaker_actor_id,
                q.extraction_run_id,
                q.quote_text,
                q.context_before,
                q.context_after,
                q.char_start,
                q.char_end,
                q.quote_type,
                q.confidence,
                q.created_at,
                a.canonical_name as speaker_name
            FROM news.quote_mentions q
            LEFT JOIN news.actors a ON a.actor_id = q.speaker_actor_id
            WHERE {where_clause}
            ORDER BY q.created_at DESC
            LIMIT :limit OFFSET :offset
        """),
        params,
    )
    rows = result.mappings().fetchall()

    items = [
        QuoteMentionWithSpeaker(
            id=row["id"],
            document_id=row["document_id"],
            speaker_actor_id=row["speaker_actor_id"],
            extraction_run_id=row["extraction_run_id"],
            quote_text=row["quote_text"],
            context_before=row["context_before"],
            context_after=row["context_after"],
            char_start=row["char_start"],
            char_end=row["char_end"],
            quote_type=row["quote_type"],
            confidence=float(row["confidence"]) if row["confidence"] else None,
            created_at=row["created_at"],
            speaker_name=row["speaker_name"],
        )
        for row in rows
    ]

    return QuoteMentionListResponse(
        items=items,
        total=total,
        page=page,
        page_size=page_size,
    )


@router.get("/quotes/{quote_id}", response_model=QuoteMentionWithSpeaker)
async def get_quote(
    quote_id: UUID,
    db: Session = Depends(get_news_session),
):
    """Get a specific quote mention by ID.

    Args:
        quote_id: UUID of the quote mention.

    Returns:
        Quote mention with speaker info.

    Raises:
        HTTPException: 404 if quote not found.
    """
    result = db.execute(
        text("""
            SELECT
                q.id,
                q.document_id,
                q.speaker_actor_id,
                q.extraction_run_id,
                q.quote_text,
                q.context_before,
                q.context_after,
                q.char_start,
                q.char_end,
                q.quote_type,
                q.confidence,
                q.created_at,
                a.canonical_name as speaker_name
            FROM news.quote_mentions q
            LEFT JOIN news.actors a ON a.actor_id = q.speaker_actor_id
            WHERE q.id = :quote_id
        """),
        {"quote_id": quote_id},
    )
    row = result.mappings().fetchone()

    if not row:
        raise HTTPException(status_code=404, detail="Quote not found")

    return QuoteMentionWithSpeaker(
        id=row["id"],
        document_id=row["document_id"],
        speaker_actor_id=row["speaker_actor_id"],
        extraction_run_id=row["extraction_run_id"],
        quote_text=row["quote_text"],
        context_before=row["context_before"],
        context_after=row["context_after"],
        char_start=row["char_start"],
        char_end=row["char_end"],
        quote_type=row["quote_type"],
        confidence=float(row["confidence"]) if row["confidence"] else None,
        created_at=row["created_at"],
        speaker_name=row["speaker_name"],
    )


@router.get("/documents/{document_id}/quotes", response_model=QuoteMentionListResponse)
async def get_document_quotes(
    document_id: UUID,
    page: int = Query(1, ge=1, description="Page number"),
    page_size: int = Query(25, ge=1, le=100, description="Items per page"),
    db: Session = Depends(get_news_session),
):
    """Get all quotes from a specific document.

    Args:
        document_id: UUID of the document.
        page: Page number for pagination.
        page_size: Number of items per page.

    Returns:
        Paginated list of quote mentions for the document.
    """
    # Get total count
    count_result = db.execute(
        text("SELECT COUNT(*) FROM news.quote_mentions WHERE document_id = :document_id"),
        {"document_id": document_id},
    )
    total: int = count_result.scalar() or 0

    # Get paginated results
    offset = (page - 1) * page_size

    result = db.execute(
        text("""
            SELECT
                q.id,
                q.document_id,
                q.speaker_actor_id,
                q.extraction_run_id,
                q.quote_text,
                q.context_before,
                q.context_after,
                q.char_start,
                q.char_end,
                q.quote_type,
                q.confidence,
                q.created_at,
                a.canonical_name as speaker_name
            FROM news.quote_mentions q
            LEFT JOIN news.actors a ON a.actor_id = q.speaker_actor_id
            WHERE q.document_id = :document_id
            ORDER BY q.char_start NULLS LAST, q.created_at
            LIMIT :limit OFFSET :offset
        """),
        {"document_id": document_id, "limit": page_size, "offset": offset},
    )
    rows = result.mappings().fetchall()

    items = [
        QuoteMentionWithSpeaker(
            id=row["id"],
            document_id=row["document_id"],
            speaker_actor_id=row["speaker_actor_id"],
            extraction_run_id=row["extraction_run_id"],
            quote_text=row["quote_text"],
            context_before=row["context_before"],
            context_after=row["context_after"],
            char_start=row["char_start"],
            char_end=row["char_end"],
            quote_type=row["quote_type"],
            confidence=float(row["confidence"]) if row["confidence"] else None,
            created_at=row["created_at"],
            speaker_name=row["speaker_name"],
        )
        for row in rows
    ]

    return QuoteMentionListResponse(
        items=items,
        total=total,
        page=page,
        page_size=page_size,
    )


@router.get("/actors/{actor_id}/quotes", response_model=QuoteMentionListResponse)
async def get_actor_quotes(
    actor_id: UUID,
    page: int = Query(1, ge=1, description="Page number"),
    page_size: int = Query(25, ge=1, le=100, description="Items per page"),
    db: Session = Depends(get_news_session),
):
    """Get all quotes attributed to a specific actor/speaker.

    Args:
        actor_id: UUID of the actor.
        page: Page number for pagination.
        page_size: Number of items per page.

    Returns:
        Paginated list of quote mentions by the actor.
    """
    # Verify actor exists
    actor_result = db.execute(
        text("SELECT canonical_name FROM news.actors WHERE actor_id = :actor_id"),
        {"actor_id": actor_id},
    )
    actor_row = actor_result.fetchone()
    if not actor_row:
        raise HTTPException(status_code=404, detail="Actor not found")

    speaker_name = actor_row[0]

    # Get total count
    count_result = db.execute(
        text("SELECT COUNT(*) FROM news.quote_mentions WHERE speaker_actor_id = :actor_id"),
        {"actor_id": actor_id},
    )
    total: int = count_result.scalar() or 0

    # Get paginated results
    offset = (page - 1) * page_size

    result = db.execute(
        text("""
            SELECT
                q.id,
                q.document_id,
                q.speaker_actor_id,
                q.extraction_run_id,
                q.quote_text,
                q.context_before,
                q.context_after,
                q.char_start,
                q.char_end,
                q.quote_type,
                q.confidence,
                q.created_at
            FROM news.quote_mentions q
            WHERE q.speaker_actor_id = :actor_id
            ORDER BY q.created_at DESC
            LIMIT :limit OFFSET :offset
        """),
        {"actor_id": actor_id, "limit": page_size, "offset": offset},
    )
    rows = result.mappings().fetchall()

    items = [
        QuoteMentionWithSpeaker(
            id=row["id"],
            document_id=row["document_id"],
            speaker_actor_id=row["speaker_actor_id"],
            extraction_run_id=row["extraction_run_id"],
            quote_text=row["quote_text"],
            context_before=row["context_before"],
            context_after=row["context_after"],
            char_start=row["char_start"],
            char_end=row["char_end"],
            quote_type=row["quote_type"],
            confidence=float(row["confidence"]) if row["confidence"] else None,
            created_at=row["created_at"],
            speaker_name=speaker_name,
        )
        for row in rows
    ]

    return QuoteMentionListResponse(
        items=items,
        total=total,
        page=page,
        page_size=page_size,
    )


# === Similarity Search Endpoint (STORY-065-009) ===


def _generate_mock_embedding(text: str) -> list[float]:
    """Generate deterministic mock embedding for testing."""
    import hashlib

    DIMENSIONS = 1536
    text_hash = hashlib.sha256(text.encode()).hexdigest()

    embedding = []
    for i in range(DIMENSIONS):
        chunk_hash = hashlib.sha256(f"{text_hash}_{i}".encode()).digest()
        value = int.from_bytes(chunk_hash[:4], "big") / (2**32) * 2 - 1
        embedding.append(value)

    # Normalize to unit length
    magnitude = sum(v**2 for v in embedding) ** 0.5
    return [v / magnitude for v in embedding]


def _generate_embedding_sync(text: str) -> list[float]:
    """
    Generate embedding for text synchronously.

    Uses OpenAI if API key available, otherwise falls back to mock.
    """
    import os

    openai_key = os.environ.get("OPENAI_API_KEY")

    if openai_key:
        try:
            import openai

            client = openai.OpenAI(api_key=openai_key)

            # Truncate if too long (rough estimate: 1 token ≈ 4 chars)
            max_chars = 8191 * 4
            if len(text) > max_chars:
                text = text[:max_chars]

            response = client.embeddings.create(
                model="text-embedding-3-small",
                input=[text],
            )
            return response.data[0].embedding
        except Exception as e:
            log.warning(f"OpenAI embedding failed, using mock: {e}")
            return _generate_mock_embedding(text)

    return _generate_mock_embedding(text)


@router.get("/similar", response_model=SimilaritySearchResponse)
async def find_similar_propositions(
    query_text: str = Query(..., min_length=1, description="Query text to find similar propositions"),
    limit: int = Query(default=10, ge=1, le=100, description="Maximum results to return"),
    min_similarity: float = Query(default=0.5, ge=0.0, le=1.0, description="Minimum similarity score"),
    db: Session = Depends(get_news_session),
):
    """
    Find propositions semantically similar to the given text.

    Uses pgvector cosine similarity to find the most similar propositions
    based on their embeddings.

    Args:
        query_text: Query text to search for similar propositions
        limit: Maximum number of results (1-100, default 10)
        min_similarity: Minimum cosine similarity threshold (0-1, default 0.5)

    Returns:
        List of similar propositions with similarity scores, ordered by similarity.

    Note:
        If no propositions have embeddings yet, returns empty results.
    """
    # Generate embedding for query text
    query_embedding = _generate_embedding_sync(query_text)
    embedding_str = "[" + ",".join(str(v) for v in query_embedding) + "]"

    # Query for similar propositions using pgvector cosine distance
    result = db.execute(
        text("""
            SELECT
                id,
                canonical_text,
                1 - (embedding <=> :embedding::vector) AS similarity
            FROM news.propositions
            WHERE embedding IS NOT NULL
            ORDER BY embedding <=> :embedding::vector
            LIMIT :limit
        """),
        {"embedding": embedding_str, "limit": limit},
    )
    rows = result.mappings().fetchall()

    # Filter by minimum similarity and build response
    results = [
        SimilarPropositionResponse(
            proposition_id=row["id"],
            canonical_text=row["canonical_text"],
            similarity=float(row["similarity"]),
        )
        for row in rows
        if row["similarity"] >= min_similarity
    ]

    return SimilaritySearchResponse(
        query_text=query_text,
        results=results,
        total=len(results),
    )
