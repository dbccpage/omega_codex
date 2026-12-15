"""
--- yaml
title: schemas
file_name: schemas.py
file_location: ~/anomalon/anomalon_kernel/application/services/news/schemas.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Pydantic schemas for news pipeline API.

These schemas define the request/response models for the news source
management API.
"""

from datetime import datetime
from typing import Optional
from uuid import UUID

from pydantic import BaseModel, Field


class SourceBase(BaseModel):
    """Base source fields for create/update."""

    name: str = Field(..., min_length=1, max_length=255, description="Human-readable source name")
    code: str = Field(
        ...,
        min_length=1,
        max_length=50,
        pattern=r"^[a-z0-9_-]+$",
        description="Unique source code (lowercase, underscores)",
    )
    tier: int = Field(default=2, ge=1, le=4, description="Reliability tier (1=wire services, 4=adversarial)")
    language: str = Field(default="en", max_length=10, description="ISO 639-1 language code")
    country: Optional[str] = Field(default=None, max_length=3, description="ISO 3166-1 alpha-3 country code")
    feed_url: Optional[str] = Field(default=None, description="RSS/Atom feed URL")
    api_endpoint: Optional[str] = Field(default=None, description="API endpoint if applicable")
    is_adversarial: bool = Field(default=False, description="Flag for state-controlled/propaganda sources")
    is_active: bool = Field(default=True, description="Whether source is being actively ingested")


class SourceCreate(SourceBase):
    """Schema for creating a new source."""


class SourceUpdate(BaseModel):
    """Schema for updating source fields (all optional)."""

    name: Optional[str] = Field(default=None, min_length=1, max_length=255)
    tier: Optional[int] = Field(default=None, ge=1, le=4)
    language: Optional[str] = Field(default=None, max_length=10)
    country: Optional[str] = Field(default=None, max_length=3)
    feed_url: Optional[str] = None
    api_endpoint: Optional[str] = None
    is_adversarial: Optional[bool] = None
    is_active: Optional[bool] = None
    calibration_score: Optional[float] = Field(default=None, ge=0.0, le=1.0)
    contradiction_rate: Optional[float] = Field(default=None, ge=0.0, le=1.0)


class SourceResponse(SourceBase):
    """Schema for source response."""

    source_id: UUID
    calibration_score: float = Field(default=0.5, description="Brier-style accuracy score")
    contradiction_rate: float = Field(default=0.0, description="How often contradicted by other sources")
    total_documents: int = Field(default=0, description="Total documents ingested from source")
    last_ingested_at: Optional[datetime] = None
    created_at: datetime
    updated_at: Optional[datetime] = None

    class Config:
        """Pydantic config."""

        from_attributes = True


class SourceListResponse(BaseModel):
    """Schema for paginated source list."""

    items: list[SourceResponse]
    total: int
    page: int
    page_size: int


class SourceFilter(BaseModel):
    """Query parameters for filtering sources."""

    tier: Optional[int] = Field(default=None, ge=1, le=4, description="Filter by tier")
    language: Optional[str] = Field(default=None, max_length=10, description="Filter by language")
    is_adversarial: Optional[bool] = Field(default=None, description="Filter adversarial sources")
    is_active: Optional[bool] = Field(default=None, description="Filter active sources")
    page: int = Field(default=1, ge=1, description="Page number")
    page_size: int = Field(default=25, ge=1, le=100, description="Items per page")


class DocumentResponse(BaseModel):
    """Schema for document response (for reference)."""

    document_id: UUID
    source_id: UUID
    title: str
    url: str
    content_hash: str
    language: str
    published_at: Optional[datetime] = None
    ingested_at: datetime
    drive_h: Optional[float] = None
    drive_f: Optional[float] = None
    drive_d: Optional[float] = None
    is_processed: bool

    class Config:
        """Pydantic config."""

        from_attributes = True


# === Pipeline Schemas ===


class PipelineStatusResponse(BaseModel):
    """Pipeline health status from news.pipeline_counts view."""

    # Scraping stage
    pending_scrapes: int = 0
    scraping: int = 0
    scraped: int = 0
    scrape_errors: int = 0

    # Raw processing stage
    pending_raw: int = 0
    raw_processing: int = 0
    raw_done: int = 0
    raw_errors: int = 0

    # Text extraction stage
    pending_texts: int = 0
    text_processing: int = 0
    text_done: int = 0
    text_errors: int = 0

    # Claims stage
    total_claims: int = 0
    total_scores: int = 0
    total_subclaims: int = 0


class TextBlobResponse(BaseModel):
    """Response for a single text blob."""

    id: int
    site_scrape_url_id: int
    url: Optional[str] = None
    source_code: Optional[str] = None

    # Extracted text
    title: str = ""
    text_preview: str = Field(default="", description="First 500 chars of text2")
    text_length: int = 0

    # Metadata from tags/kvp
    authors: list[str] = []
    publish_date: Optional[str] = None
    keywords: list[str] = []

    status: str
    extraction_method: str
    created_at: datetime


class TextBlobListResponse(BaseModel):
    """Paginated list of text blobs."""

    items: list[TextBlobResponse]
    total: int
    page: int
    page_size: int


class SeedURLRequest(BaseModel):
    """Request to seed URLs into pipeline."""

    urls: list[tuple[str, str]] = Field(
        ...,
        description="List of (source_code, url) tuples",
        min_length=1,
    )


class SeedURLResponse(BaseModel):
    """Response from seeding URLs."""

    seeded: int = Field(..., description="Number of new URLs seeded")
    skipped: int = Field(..., description="Number of duplicate URLs skipped")
    errors: list[str] = Field(default_factory=list, description="Error messages for failed URLs")


# === Claims Schemas ===


class SubclaimResponse(BaseModel):
    """Response for a single subclaim."""

    id: int
    claim_id: int
    subclaim_text: str
    subclaim_type: Optional[str] = None
    subclaim_index: int = 0
    verification_category: list[str] = []
    justification: Optional[str] = None


class ClaimScoreResponse(BaseModel):
    """Response for a claim's bullshit score."""

    id: int
    claim_id: int
    bullshit_score: float = Field(..., ge=0.0, le=1.0)
    component_scores: dict = {}
    score_explanation: Optional[str] = None


class ClaimResponse(BaseModel):
    """Response for a single claim with score and subclaims."""

    id: int
    site_scrape_url_id: int
    claim_text: str
    claim_type: Optional[str] = None
    claim_index: int = 0
    speaker: Optional[str] = None
    source_role: Optional[str] = None

    # Nested score and subclaims
    score: Optional[ClaimScoreResponse] = None
    subclaims: list[SubclaimResponse] = []


class TextBlobDetailResponse(BaseModel):
    """Detailed response for a single text blob with full text and claims."""

    id: int
    site_scrape_url_id: int
    url: Optional[str] = None
    source_code: Optional[str] = None

    # Full extracted text
    title: str = ""
    text1_html: Optional[str] = None
    text2_html: Optional[str] = None
    text3_html: Optional[str] = None
    text_length: int = 0

    # Metadata from tags/kvp
    authors: list[str] = []
    publish_date: Optional[str] = None
    keywords: list[str] = []
    tags: dict = {}
    kvp: dict = {}

    status: str
    extraction_method: str
    created_at: datetime

    # Related claims
    claims: list[ClaimResponse] = []


# === Argumentation Schema (Sprint 061) ===


class FallacyResponse(BaseModel):
    """Response for a logical fallacy from the dictionary."""

    fallacy_id: int
    name: str
    description: str
    example: Optional[str] = None
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class FallacyListResponse(BaseModel):
    """List of fallacies."""

    items: list[FallacyResponse]
    total: int


class ExtractionRunResponse(BaseModel):
    """Response for an LLM extraction run (provenance tracking)."""

    id: int
    site_scrape_url_id: int
    text_blob_id: Optional[int] = None
    pipeline_name: str = "default"
    pipeline_version: str
    llm_model: str
    prompt_version: str
    parameters: Optional[dict] = None
    status: str = "done"
    error_message: Optional[str] = None
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class ExtractionRunCreate(BaseModel):
    """Create a new extraction run."""

    site_scrape_url_id: int
    text_blob_id: Optional[int] = None
    pipeline_name: str = Field(default="default")
    pipeline_version: str
    llm_model: str
    prompt_version: str
    parameters: Optional[dict] = None


class PropositionResponse(BaseModel):
    """Response for a canonical proposition."""

    id: int
    canonical_text: str
    normalized_text: Optional[str] = None
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class ClaimMentionResponse(BaseModel):
    """Response for an atomic claim mention with span anchoring."""

    id: int
    site_scrape_url_id: int
    extraction_run_id: Optional[int] = None
    text_blob_id: Optional[int] = None
    proposition_id: Optional[int] = None
    claim_text: str
    claim_index: int
    span_start: Optional[int] = None
    span_end: Optional[int] = None
    source_role: Optional[str] = None
    speaker: Optional[str] = None
    speaker_actor_id: Optional[UUID] = None
    evidence_fragments: Optional[dict] = None
    ambiguity_flags: Optional[dict] = None
    created_at: datetime

    # Speech act classification (Sprint 063)
    speech_act_id: Optional[int] = None

    class Config:
        """Pydantic config."""

        from_attributes = True


class ClaimMentionCreate(BaseModel):
    """Create a new claim mention."""

    site_scrape_url_id: int
    extraction_run_id: Optional[int] = None
    text_blob_id: Optional[int] = None
    proposition_id: Optional[int] = None
    claim_text: str
    claim_index: int
    span_start: Optional[int] = Field(default=None, ge=0)
    span_end: Optional[int] = Field(default=None, ge=1)
    source_role: Optional[str] = None
    speaker: Optional[str] = None
    speaker_actor_id: Optional[UUID] = None
    evidence_fragments: Optional[dict] = None
    ambiguity_flags: Optional[dict] = None


class ClaimComponentResponse(BaseModel):
    """Response for a compound claim decomposition component."""

    id: int
    parent_claim_mention_id: int
    child_claim_mention_id: int
    component_type: str
    component_index: int
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class ArgumentLinkResponse(BaseModel):
    """Response for an argument link (premise -> conclusion edge)."""

    id: int
    site_scrape_url_id: int
    extraction_run_id: Optional[int] = None
    premise_claim_mention_id: int
    conclusion_claim_mention_id: int
    link_type: str
    warrant_text: Optional[str] = None
    confidence: Optional[float] = Field(default=None, ge=0.0, le=1.0)
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class ArgumentLinkCreate(BaseModel):
    """Create a new argument link."""

    site_scrape_url_id: int
    extraction_run_id: Optional[int] = None
    premise_claim_mention_id: int
    conclusion_claim_mention_id: int
    link_type: str = Field(..., description="support|attack|undercut|rebut")
    warrant_text: Optional[str] = None
    confidence: Optional[float] = Field(default=None, ge=0.0, le=1.0)


class ArgumentLinkFallacyResponse(BaseModel):
    """Response for a fallacy detected on an argument link."""

    argument_link_id: int
    fallacy_id: int
    fallacy_name: Optional[str] = None
    confidence: Optional[float] = Field(default=None, ge=0.0, le=1.0)
    notes: Optional[str] = None
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class ArgumentLinkWithFallaciesResponse(ArgumentLinkResponse):
    """Argument link with nested fallacies."""

    fallacies: list[ArgumentLinkFallacyResponse] = []


class ClaimMentionDetailResponse(ClaimMentionResponse):
    """Claim mention with nested argument links and components."""

    # Argument links where this claim is the premise
    outgoing_links: list[ArgumentLinkWithFallaciesResponse] = []
    # Argument links where this claim is the conclusion
    incoming_links: list[ArgumentLinkWithFallaciesResponse] = []
    # Child components (if this is a compound claim)
    components: list[ClaimComponentResponse] = []


# === Actor Normalization Schema (Sprint 062) ===


class ActorBase(BaseModel):
    """Base actor fields for create/update."""

    actor_type: str = Field(
        ...,
        description="Actor type: person, org, group, gov, unknown",
    )
    canonical_name: str = Field(..., min_length=1, description="Canonical actor name")
    country: Optional[str] = Field(default=None, max_length=3, description="ISO 3166-1 alpha-3 country code")
    description: Optional[str] = Field(default=None, description="Actor description")
    wikidata_id: Optional[str] = Field(default=None, description="Wikidata Q-identifier")


class ActorCreate(ActorBase):
    """Schema for creating a new actor."""


class ActorResponse(ActorBase):
    """Response for a canonical actor entity."""

    actor_id: UUID
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class ActorListResponse(BaseModel):
    """List of actors with pagination."""

    items: list[ActorResponse]
    total: int
    page: int
    page_size: int


class ActorAliasBase(BaseModel):
    """Base actor alias fields."""

    alias_text: str = Field(..., min_length=1, description="Surface form text")
    alias_norm: Optional[str] = Field(default=None, description="Normalized form for fuzzy matching")
    language: Optional[str] = Field(default=None, max_length=10, description="ISO 639-1 language code")
    source_hint: Optional[str] = Field(
        default=None,
        description="Source hint: byline, quote, headline, metadata",
    )


class ActorAliasCreate(ActorAliasBase):
    """Schema for creating an actor alias."""

    actor_id: UUID


class ActorAliasResponse(ActorAliasBase):
    """Response for an actor alias (surface form)."""

    actor_alias_id: UUID
    actor_id: UUID
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class DocumentAuthorResponse(BaseModel):
    """Response for a document-author relationship."""

    document_id: UUID
    actor_id: UUID
    author_order: int = Field(default=1, ge=1)
    author_role: str = Field(default="author")
    byline_text: Optional[str] = None
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class DocumentAuthorCreate(BaseModel):
    """Schema for creating a document-author relationship."""

    document_id: UUID
    actor_id: UUID
    author_order: int = Field(default=1, ge=1)
    author_role: str = Field(default="author", description="author, coauthor, editor, contributor")
    byline_text: Optional[str] = None


class DocumentScoreBase(BaseModel):
    """Base document score fields."""

    score_type: str = Field(..., description="Score type: bs, reliability, bias, clickbait")
    score_value: float = Field(..., ge=0.0, le=1.0, description="Score value 0-1")
    component_scores: Optional[dict] = Field(default=None, description="Component score breakdown")
    evidence: Optional[dict] = Field(default=None, description="Evidence references")
    explanation: Optional[str] = Field(default=None, description="Human-readable explanation")
    llm_model: str = Field(..., description="LLM model used for scoring")
    prompt_version: str = Field(..., description="Prompt version identifier")


class DocumentScoreCreate(DocumentScoreBase):
    """Schema for creating a document score."""

    document_id: UUID


class DocumentScoreResponse(DocumentScoreBase):
    """Response for a versioned document score."""

    document_score_id: UUID
    document_id: UUID
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class ActorScoreBase(BaseModel):
    """Base actor score fields."""

    score_type: str = Field(..., description="Score type: bs, reliability")
    score_value: float = Field(..., ge=0.0, le=1.0, description="Score value 0-1")
    score_window: Optional[str] = Field(default=None, description="Time window: 30d, 90d, all_time")
    window_start: Optional[datetime] = None
    window_end: Optional[datetime] = None
    article_count: Optional[int] = Field(default=None, ge=0)
    component_scores: Optional[dict] = None
    rationale: Optional[str] = None
    llm_model: str
    prompt_version: str


class ActorScoreCreate(ActorScoreBase):
    """Schema for creating an actor score."""

    actor_id: UUID


class ActorScoreResponse(ActorScoreBase):
    """Response for a versioned actor score."""

    actor_score_id: UUID
    actor_id: UUID
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class SourceScoreBase(BaseModel):
    """Base source score fields."""

    score_type: str = Field(..., description="Score type: calibration, contradiction_rate, bs")
    score_value: float = Field(..., ge=0.0, le=1.0, description="Score value 0-1")
    evidence: Optional[dict] = None
    llm_model: str
    prompt_version: str


class SourceScoreCreate(SourceScoreBase):
    """Schema for creating a source score."""

    source_id: UUID


class SourceScoreResponse(SourceScoreBase):
    """Response for a versioned source score."""

    source_score_id: UUID
    source_id: UUID
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class ActorSourceAffiliationResponse(BaseModel):
    """Response for an actor-source affiliation."""

    actor_id: UUID
    source_id: UUID
    affiliation_role: str = Field(default="author")
    start_date: Optional[datetime] = None
    end_date: Optional[datetime] = None
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class ActorSourceAffiliationCreate(BaseModel):
    """Schema for creating an actor-source affiliation."""

    actor_id: UUID
    source_id: UUID
    affiliation_role: str = Field(default="author", description="author, editor, contributor")
    start_date: Optional[datetime] = None
    end_date: Optional[datetime] = None


class DocumentHoverCardAuthor(BaseModel):
    """Author info in hover card."""

    actor_id: UUID
    name: str
    role: str
    order: int
    bs_score: Optional[float] = Field(default=None, ge=0.0, le=1.0)
    bs_scored_at: Optional[datetime] = None


class DocumentHoverCardResponse(BaseModel):
    """Response for document hover card view."""

    document_id: UUID
    title: Optional[str] = None
    url: Optional[str] = None
    published_at: Optional[datetime] = None
    ingested_at: Optional[datetime] = None
    language: Optional[str] = None
    tags: Optional[list] = None

    # Source info
    source_id: UUID
    source_name: Optional[str] = None
    source_code: Optional[str] = None
    source_tier: Optional[int] = None
    calibration_score: Optional[float] = None
    contradiction_rate: Optional[float] = None
    is_adversarial: Optional[bool] = None

    # Document score
    doc_bs_score: Optional[float] = Field(default=None, ge=0.0, le=1.0)
    doc_bs_scored_at: Optional[datetime] = None
    doc_bs_components: Optional[dict] = None
    doc_bs_explanation: Optional[str] = None

    # Drive scores (baked)
    doc_drive_h: Optional[float] = None
    doc_drive_f: Optional[float] = None
    doc_drive_d: Optional[float] = None

    # Authors
    authors: list[DocumentHoverCardAuthor] = []

    class Config:
        """Pydantic config."""

        from_attributes = True


# === Quotes & Entity Mentions Schema (Sprint 063) ===


class SpeechActResponse(BaseModel):
    """Response for a speech act from Searle's taxonomy."""

    id: int
    code: str
    name: str
    description: Optional[str] = None
    category: str = Field(
        ...,
        description="Searle category: representative, directive, commissive, expressive, declarative",
    )
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class SpeechActListResponse(BaseModel):
    """List of speech acts."""

    items: list[SpeechActResponse]
    total: int


class QuoteMentionBase(BaseModel):
    """Base quote mention fields."""

    quote_text: str = Field(..., min_length=1, description="The quoted text")
    context_before: Optional[str] = Field(default=None, description="Context before the quote")
    context_after: Optional[str] = Field(default=None, description="Context after the quote")
    char_start: Optional[int] = Field(default=None, ge=0, description="Character offset start")
    char_end: Optional[int] = Field(default=None, ge=1, description="Character offset end")
    quote_type: str = Field(
        default="direct",
        description="Quote type: direct, indirect, paraphrase",
    )
    confidence: Optional[float] = Field(default=None, ge=0.0, le=1.0)


class QuoteMentionCreate(QuoteMentionBase):
    """Schema for creating a quote mention."""

    document_id: UUID
    speaker_actor_id: Optional[UUID] = None
    extraction_run_id: Optional[int] = None


class QuoteMentionResponse(QuoteMentionBase):
    """Response for a quote mention."""

    id: UUID
    document_id: UUID
    speaker_actor_id: Optional[UUID] = None
    extraction_run_id: Optional[int] = None
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class QuoteMentionWithSpeaker(QuoteMentionResponse):
    """Quote mention with speaker actor info."""

    speaker_name: Optional[str] = None
    speaker_type: Optional[str] = None


class QuoteMentionListResponse(BaseModel):
    """Paginated list of quote mentions with speaker info."""

    items: list[QuoteMentionWithSpeaker]
    total: int
    page: int
    page_size: int


class QuoteClaimLinkBase(BaseModel):
    """Base quote-claim link fields."""

    relation_type: str = Field(
        default="illustrates",
        description="Relation type: supports, refutes, illustrates",
    )
    confidence: Optional[float] = Field(default=None, ge=0.0, le=1.0)


class QuoteClaimLinkCreate(QuoteClaimLinkBase):
    """Schema for creating a quote-claim link."""

    quote_id: UUID
    claim_mention_id: int


class QuoteClaimLinkResponse(QuoteClaimLinkBase):
    """Response for a quote-claim link."""

    quote_id: UUID
    claim_mention_id: int
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class DocumentActorMentionBase(BaseModel):
    """Base document-actor mention fields."""

    mention_text: str = Field(..., min_length=1, description="Surface form of the mention")
    char_start: Optional[int] = Field(default=None, ge=0)
    char_end: Optional[int] = Field(default=None, ge=1)
    mention_type: str = Field(
        default="named",
        description="Mention type: named, pronominal, descriptive",
    )
    is_speaker: bool = Field(default=False, description="Whether this mention is as a speaker")


class DocumentActorMentionCreate(DocumentActorMentionBase):
    """Schema for creating a document-actor mention."""

    document_id: UUID
    actor_id: UUID


class DocumentActorMentionResponse(DocumentActorMentionBase):
    """Response for a document-actor mention."""

    id: UUID
    document_id: UUID
    actor_id: UUID
    created_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class DocumentActorMentionListResponse(BaseModel):
    """Paginated list of document-actor mentions."""

    items: list[DocumentActorMentionResponse]
    total: int
    page: int
    page_size: int


class ActorProfileBase(BaseModel):
    """Base actor profile fields."""

    bio: Optional[str] = Field(default=None, description="Short biography")
    image_url: Optional[str] = Field(default=None, description="Profile image URL")
    wikipedia_url: Optional[str] = Field(default=None, description="Wikipedia page URL")
    twitter_handle: Optional[str] = Field(default=None, description="Twitter/X handle")


class ActorProfileCreate(ActorProfileBase):
    """Schema for creating/updating an actor profile."""

    actor_id: UUID


class ActorProfileResponse(ActorProfileBase):
    """Response for an actor profile."""

    actor_id: UUID
    updated_at: datetime

    class Config:
        """Pydantic config."""

        from_attributes = True


class ActorWithProfileResponse(ActorResponse):
    """Actor with nested profile information."""

    profile: Optional[ActorProfileResponse] = None


# === Similarity Search Schemas ===


class SimilarPropositionResponse(BaseModel):
    """Response for a similar proposition match."""

    proposition_id: int = Field(..., description="ID of the matching proposition")
    canonical_text: str = Field(..., description="Canonical text of the proposition")
    similarity: float = Field(..., ge=0.0, le=1.0, description="Cosine similarity score")


class SimilaritySearchResponse(BaseModel):
    """Response for similarity search endpoint."""

    query_text: str = Field(..., description="Original query text")
    results: list[SimilarPropositionResponse] = Field(
        default_factory=list, description="Similar propositions ordered by similarity"
    )
    total: int = Field(default=0, description="Number of results returned")
