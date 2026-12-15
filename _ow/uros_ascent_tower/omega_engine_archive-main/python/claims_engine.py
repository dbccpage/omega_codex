"""
--- yaml
title: claims_engine
file_name: claims_engine.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/components/claims_engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Claims Engine - LLM batch pipeline for claim extraction and scoring.

Pipeline:
    1. identify_claims(TEXT2) → CLAIMS[]
    2. score_bullshit(claim) → bullshit_score for each claim
    3. identify_subclaims(claim) → subclaims[] for each claim

Status transitions:
    pending → processing → done | error
"""

import asyncio
import json
import logging
from datetime import datetime
from typing import TYPE_CHECKING, Any, ClassVar, Optional

import anthropic
from sqlalchemy.ext.asyncio import AsyncSession


from anomalon_kernel.infrastructure.service_components.service_base.engine import Engine

from anomalon_kernel.infrastructure.configuration.config_service import ConfigService
from anomalon_kernel.infrastructure.database_contexts.db_context_postgres import PostgresContext as SqlAlchemyDbContext
from anomalon_kernel.infrastructure.database.uow import SqlAlchemyUnitOfWork
from anomalon_kernel.infrastructure.repositories.database.news_repository import NewsRepository
from anomalon_kernel.domain.news.text_blob import TextBlob
from anomalon_kernel.domain.news.claim import Claim
from anomalon_kernel.domain.news.claim_score import ClaimScore
from anomalon_kernel.domain.news.subclaim import Subclaim
from anomalon_kernel.infrastructure.settings import get_settings

if TYPE_CHECKING:
    from anomalon_kernel.application.services.cognitive_warfare.service import CognitiveWarfareService

logger = logging.getLogger(__name__)

# Batch settings
DEFAULT_BATCH_SIZE = 5  # Process 5 text_blobs at once
MAX_BATCH_SIZE = 10



print("Defining ClaimsEngine class...")
class ClaimsEngine(Engine):
    print("Inside ClaimsEngine class body...")
    """
    LLM batch pipeline for claim extraction and bullshit scoring.


    Input: news.text_blobs WHERE status='pending'
    Output: news.claims, news.claim_scores, news.subclaims
    """

    table_name: ClassVar[str] = "news.text_blobs"
    id_column: ClassVar[str] = "id"
    status_column: ClassVar[str] = "status"
    pending_status: ClassVar[str] = "pending"
    processing_status: ClassVar[str] = "processing"
    done_status: ClassVar[str] = "done"
    error_status: ClassVar[str] = "error"

    # LLM settings
    prompt_version: str = "v1"

    def __init__(
        self,
        worker_id: int = 0,
        poll_interval: float = 5.0,  # Slower polling for LLM work
        batch_size: int = DEFAULT_BATCH_SIZE,
        llm_client: Any | None = None,
        cog_warfare_service: "CognitiveWarfareService | None" = None,
        use_cog_warfare_enhancement: bool = False,
        db_context: Optional[SqlAlchemyDbContext] = None,
    ):
        """
        Initialize claims engine.

        Args:
            worker_id: Worker instance ID
            poll_interval: Polling interval when idle
            batch_size: Number of text_blobs to process per batch
            llm_client: Optional LLM client (for testing/mocking)
            cog_warfare_service: Optional CognitiveWarfareService for enhanced scoring
            use_cog_warfare_enhancement: Enable cognitive warfare context in LLM prompts
            db_context: Optional DAL context
        """
        # Initialize Engine with None pool as we use DAL context
        super().__init__(pool=None, worker_id=worker_id, poll_interval=poll_interval)  # type: ignore
        
        # Use provided context or create default one
        if db_context:
            self.db_context = db_context
        else:
            self.db_context = SqlAlchemyDbContext(get_settings())

        self.config = ConfigService()
        self.batch_size = min(batch_size, MAX_BATCH_SIZE)
        self.llm_model = self.config.get_anthropic_model()

        # Initialize Anthropic client if not provided
        if llm_client is None:
            settings = get_settings()
            if settings.anthropic_api_key:
                self.llm_client = anthropic.AsyncAnthropic(api_key=settings.anthropic_api_key)
            else:
                logger.warning("No Anthropic API key configured - claims engine will use mock responses")
                self.llm_client = None  # type: ignore[assignment]
        else:
            self.llm_client = llm_client

        # Cognitive warfare enhancement (optional)
        self.cog_warfare_service = cog_warfare_service
        self.use_cog_warfare_enhancement = use_cog_warfare_enhancement and cog_warfare_service is not None
        self._logged_cognitive_context_disabled: bool = False

        # Entity storage for current job
        self._current_text_blob: Optional[TextBlob] = None
        self._claims: list[Claim] = []
        self._claim_scores: list[ClaimScore] = []
        self._subclaims: list[Subclaim] = []

    async def run_once(self) -> bool:
        """
        Process a single job if available (DAL variant).

        Overrides Engine.run_once to use DbContext/Repository.
        """
        start_time = datetime.now()
        job_id = None

        try:
            # Phase 1: Acquire job
            # We use a distinct session for acquisition to keep the transaction short
            async with self.db_context.session() as session:
                async with SqlAlchemyUnitOfWork(session) as uow:
                    repo = NewsRepository(session)
                    job = await repo.get_next_pending_job()
                    
                    if not job:
                        return False
                    
                    # Store job info for processing
                    job_id = job.id
                    # We need to detach or clone the job data needed for processing if we close the session?
                    # Or we just keep the session open?
                    # Usually keeping session open for long LLM calls is bad practice (locks connection).
                    # So we extract data and close session.
                    # But if we modify the job entity later, we need to re-attach or fetch it.
                    # Here we extract what we need.
                    job_data = {
                        "id": job.id,
                        "site_scrape_url_id": job.site_scrape_url_id,
                        "text2_html": job.text2_html,
                        "tags": job.tags,
                        "kvp": job.kvp
                    }
                    
                    # Commit the status change ("processing")
                    await uow.commit()

            # Phase 2: Process (Long running, outside DB transaction)
            # Create temporary entity for local context (not attached to session yet)
            # We reconstruct a detached TextBlob for passing around if needed, or just use the dict/ID.
            # Ideally we pass domain objects. Let's make a detached instance.
            self._current_text_blob = TextBlob(
                id=job_data["id"],
                site_scrape_url_id=job_data["site_scrape_url_id"],
                text2_html=job_data["text2_html"],
                tags=job_data["tags"],
                kvp=job_data["kvp"]
            )
            
            await self.process_job(self._current_text_blob)

            # Phase 3: Save results
            # New transaction for saving
            async with self.db_context.session() as session:
                async with SqlAlchemyUnitOfWork(session) as uow:
                    repo = NewsRepository(session)
                    
                    # We might need to re-fetch the job to attach it to this session if we want to update it via ORM
                    # Or use the repo method that effectively runs an UPDATE query by ID.
                    
                    await self.save_results(repo)
                    await repo.mark_job_done(job_id)
                    await uow.commit()

            elapsed_ms = (datetime.now() - start_time).total_seconds() * 1000
            self._jobs_processed += 1
            self._jobs_succeeded += 1
            logger.info(f"{self.name} processed job {job_id} in {elapsed_ms:.1f}ms")
            return True

        except Exception as e:
            elapsed_ms = (datetime.now() - start_time).total_seconds() * 1000
            self._jobs_processed += 1
            self._jobs_failed += 1
            logger.error(f"{self.name} failed job {job_id} after {elapsed_ms:.1f}ms: {e}")

            if job_id:
                try:
                    async with self.db_context.session() as session:
                        async with SqlAlchemyUnitOfWork(session) as uow:
                            repo = NewsRepository(session)
                            await repo.mark_job_failed(job_id, str(e))
                            await uow.commit()
                except Exception as db_err:
                    logger.error(f"Failed to mark job {job_id} as failed: {db_err}")

            return True
        finally:
            self._current_text_blob = None
            self._claims = []
            self._claim_scores = []
            self._subclaims = []

    async def process_job(self, job: TextBlob) -> None:
        """
        Run LLM pipeline: extract claims, score bullshit, identify subclaims.
        
        Args:
            job: Detached TextBlob entity
        """
        text_blob_id = job.id
        site_scrape_url_id = job.site_scrape_url_id
        text2 = job.text2_html or ""
        tags = job.tags
        kvp = job.kvp

        if not text2.strip():
            raise ValueError("No text content to analyze")

        # Step 1: Extract claims from text
        claims_raw = await self._identify_claims(text2, tags, kvp)

        if not claims_raw:
            logger.info(f"No claims extracted from text_blob {text_blob_id}")
            return

        # Step 2: Score each claim for bullshit & Create Claim Entities
        for idx, claim_data in enumerate(claims_raw):
            claim = Claim(
                site_scrape_url_id=site_scrape_url_id,
                claim_text=claim_data.get("claim_text", ""),
                claim_index=idx,
                claim_type=claim_data.get("claim_type", "factual"),
                source_role=claim_data.get("source_role", "body"),
                speaker=claim_data.get("speaker"),
                evidence_fragments=claim_data.get("evidence_fragments", []),
                llm_model=self.llm_model,
                prompt_version=self.prompt_version,
                created_at=datetime.utcnow()
            )
            self._claims.append(claim)

        # Step 3: Batch score claims for bullshit
        claim_texts = [c.claim_text for c in self._claims]
        scores_raw = await self._score_bullshit_batch(claim_texts)

        for idx, score_data in enumerate(scores_raw):
            # We link to claim by index logic since we don't have claim IDs yet
            # We'll create the entity and link it later during save
            score = ClaimScore(
                # claim_id will be set during save
                bullshit_score=score_data.get("bullshit_score", 0.5),
                component_scores=score_data.get("component_scores", {}),
                evidence=score_data.get("evidence", {}),
                score_explanation=score_data.get("explanation", ""),
                llm_model=self.llm_model,
                prompt_version=self.prompt_version,
                created_at=datetime.utcnow()
            )
            # Store with index metadata to link later
            # (hack: attach temporary attribute to entity, or store in tuple)
            score._temp_claim_index = idx  # type: ignore
            self._claim_scores.append(score)

        # Step 4: Extract subclaims for each claim
        for idx, claim_text in enumerate(claim_texts):
            subclaims_raw = await self._identify_subclaims(claim_text)
            for sub_idx, sub_data in enumerate(subclaims_raw):
                subclaim = Subclaim(
                    # claim_id will be set during save
                    subclaim_type=sub_data.get("subclaim_type", "factual"),
                    subclaim_text=sub_data.get("subclaim_text", ""),
                    subclaim_index=sub_idx,
                    ambiguity_flags=sub_data.get("ambiguity_flags", {}),
                    verification_category=sub_data.get("verification_category", []),
                    justification=sub_data.get("justification", ""),
                    llm_model=self.llm_model,
                    prompt_version=self.prompt_version,
                    created_at=datetime.utcnow()
                )
                subclaim._temp_claim_index = idx  # type: ignore
                self._subclaims.append(subclaim)

    async def save_results(self, repo: NewsRepository) -> None:
        """
        Save claims, scores, and subclaims to database via repository.
        Handles dependency resolution (claim IDs).
        """
        if not self._claims:
            return

        # 1. Save Claims to get IDs
        # We need to add them to session and flush
        await repo.add_claims(self._claims)
        
        # Flush to generate IDs
        # Since repo.add_claims just adds to session, we can access session via repo or just await uow.commit() later?
        # No, we need IDs NOW to link scores/subclaims.
        # We need to explicitly flush.
        await repo.session.flush()

        # 2. Link Scores to Claims
        for score in self._claim_scores:
            idx = getattr(score, '_temp_claim_index', -1)
            if 0 <= idx < len(self._claims):
                score.claim_id = self._claims[idx].id
                # Remove temp attribute
                delattr(score, '_temp_claim_index')
        
        await repo.add_claim_scores(self._claim_scores)

        # 3. Link Subclaims to Claims
        for subclaim in self._subclaims:
            idx = getattr(subclaim, '_temp_claim_index', -1)
            if 0 <= idx < len(self._claims):
                subclaim.claim_id = self._claims[idx].id
                delattr(subclaim, '_temp_claim_index')

        await repo.add_subclaims(self._subclaims)

    async def _identify_claims(self, text: str, tags: dict | None, kvp: dict | None) -> list[dict[str, Any]]:
        """
        Extract claims from article text using LLM.
        """
        if self.llm_client is None:
            # Mock response for testing
            return self._mock_identify_claims(text)

        # Build prompt for claim extraction
        prompt = self._build_identify_claims_prompt(text, tags, kvp)

        try:
            response = await self.llm_client.messages.create(
                model=self.llm_model,
                max_tokens=4096,
                messages=[{"role": "user", "content": prompt}],
            )
            return self._parse_claims_response(response)
        except anthropic.APIError as e:
            logger.error(f"LLM claim extraction failed: {e}")
            raise

    async def _score_bullshit_batch(self, claim_texts: list[str]) -> list[dict[str, Any]]:
        """
        Score multiple claims for bullshit in a single LLM call.
        """
        if not claim_texts:
            return []
            
        if self.llm_client is None:
            # Mock response for testing
            return self._mock_score_bullshit(claim_texts)

        prompt = self._build_score_bullshit_prompt(claim_texts)

        try:
            response = await self.llm_client.messages.create(
                model=self.llm_model,
                max_tokens=4096,
                messages=[{"role": "user", "content": prompt}],
            )
            return self._parse_scores_response(response, len(claim_texts))
        except anthropic.APIError as e:
            logger.error(f"LLM bullshit scoring failed: {e}")
            raise

    async def _identify_subclaims(self, claim_text: str) -> list[dict[str, Any]]:
        """
        Extract subclaims from a single claim.
        """
        if self.llm_client is None:
            # Mock response for testing
            return self._mock_identify_subclaims(claim_text)

        prompt = self._build_subclaims_prompt(claim_text)

        try:
            response = await self.llm_client.messages.create(
                model=self.llm_model,
                max_tokens=2048,
                messages=[{"role": "user", "content": prompt}],
            )
            return self._parse_subclaims_response(response)
        except anthropic.APIError as e:
            logger.error(f"LLM subclaim extraction failed: {e}")
            raise

    def _build_identify_claims_prompt(self, text: str, tags: dict | None, kvp: dict | None) -> str:
        """Build the prompt for claim identification."""
        title = ""
        if kvp and isinstance(kvp, dict):
            title = kvp.get("title", "")

        return f"""Analyze the following article and extract all factual claims.

TITLE: {title}

ARTICLE TEXT:
{text[:8000]}  # Truncate very long articles

For each claim, provide:
- claim_text: The exact claim being made
- claim_type: One of [factual, causal, predictive, normative, attribution]
- source_role: Where the claim appears [title, headline, body, quote, caption]
- speaker: Who is making the claim (if attributable)
- evidence_fragments: Supporting text from the article

Return as JSON array:
[
  {{
    "claim_text": "...",
    "claim_type": "factual",
    "source_role": "body",
    "speaker": null,
    "evidence_fragments": ["..."]
  }}
]
"""

    def _build_score_bullshit_prompt(self, claim_texts: list[str]) -> str:
        """Build the prompt for bullshit scoring."""
        claims_list = "\n".join(f"{i + 1}. {text}" for i, text in enumerate(claim_texts))

        # Add cognitive warfare context if enabled
        cog_context = ""
        if self.use_cog_warfare_enhancement:
            context_data = self._get_cognitive_context(claim_texts)
            if context_data:
                cog_context = self._format_cognitive_context(context_data)

        return f"""Score each of the following claims for "bullshit" - the degree to which
the claim is misleading, exaggerated, unfounded, or epistemically questionable.
{cog_context}
CLAIMS:
{claims_list}

For each claim, provide:
- bullshit_score: 0.000 (solid fact) to 1.000 (pure bullshit)
- component_scores: Breakdown by signal type
- evidence: Key indicators that influenced the score
- explanation: Brief justification

Return as JSON array in same order as claims:
[
  {{
    "bullshit_score": 0.xxx,
    "component_scores": {{"vagueness": 0.x, "unfalsifiable": 0.x, ...}},
    "evidence": {{"signal_type": "evidence text"}},
    "explanation": "..."
  }}
]
"""

    def _get_cognitive_context(self, claim_texts: list[str]) -> dict[str, Any]:
        """
        Get cognitive warfare context for LLM prompt enrichment.
        """
        if not self.cog_warfare_service:
            return {}

        # Signal detection deprecated. Previously relied on detected signals
        # to query cognitive warfare context. TODO: Implement new kernel-based
        # signal detection and cognitive context retrieval.
        if self.use_cog_warfare_enhancement and not self._logged_cognitive_context_disabled:
            self._logged_cognitive_context_disabled = True
            logger.warning(
                "cognitive_context_disabled_while_enhancement_on: %s",
                "Cognitive context returns empty; detection deprecated.",
            )
        return {}

    def _format_cognitive_context(self, context: dict[str, Any]) -> str:
        """
        Format cognitive context for inclusion in LLM prompt.
        """
        if not context.get("signals"):
            return ""

        parts = ["\n## COGNITIVE WARFARE CONTEXT"]
        parts.append("The following manipulation signals were detected in these claims:")

        # Format detected signals
        if context.get("signals"):
            parts.append("\n### Detected Signals:")
            for signal in context["signals"][:5]:  # Limit to top 5
                parts.append(
                    f"- **{signal['signal_code']}** ({signal['category']}): {signal.get('description', 'N/A')}"
                )

        # Format related exploits with H/F/D weights
        if context.get("exploits"):
            parts.append("\n### Related Manipulation Techniques:")
            for exploit in context["exploits"][:3]:  # Limit to top 3
                hfd = (
                    f"H:{exploit['hunger_weight']:.1f}/F:{exploit['fear_weight']:.1f}/D:{exploit['desire_weight']:.1f}"
                )
                parts.append(f"- **{exploit['exploit_name']}** ({hfd}): {exploit.get('description', 'N/A')[:100]}")

        # Format component mappings
        if context.get("component_mappings"):
            parts.append("\n### Score Component Hints:")
            dims: dict[str, list[str]] = {}
            for mapping in context["component_mappings"]:
                dim = mapping["component_dimension"]
                if dim not in dims:
                    dims[dim] = []
                dims[dim].append(mapping["signal_code"])
            for dim, signals in dims.items():
                parts.append(f"- {dim}: {', '.join(signals)}")

        parts.append("")  # Empty line after context
        return "\n".join(parts)

    def _build_subclaims_prompt(self, claim_text: str) -> str:
        """Build the prompt for subclaim extraction."""
        return f"""Decompose the following claim into its constituent subclaims.

CLAIM: {claim_text}

For each subclaim, provide:
- subclaim_text: The atomic subclaim
- subclaim_type: One of [factual, interpretive, framing]
- ambiguity_flags: Any ambiguous terms or references
- verification_category: How this could be verified [statistics, expert, document, ...]
- justification: Why this is a distinct subclaim

Return as JSON array:
[
  {{
    "subclaim_text": "...",
    "subclaim_type": "factual",
    "ambiguity_flags": {{}},
    "verification_category": ["statistics"],
    "justification": "..."
  }}
]
"""

    def _parse_claims_response(self, response: Any) -> list[dict[str, Any]]:
        """Parse LLM response for claims."""
        try:
            content = response.content[0].text if response.content else ""
            start = content.find("[")
            end = content.rfind("]") + 1
            if start >= 0 and end > start:
                return json.loads(content[start:end])
            return []
        except (json.JSONDecodeError, IndexError) as e:
            logger.warning(f"Failed to parse claims response: {e}")
            return []

    def _parse_scores_response(self, response: Any, expected_count: int) -> list[dict[str, Any]]:
        """Parse LLM response for scores."""
        try:
            content = response.content[0].text if response.content else ""
            start = content.find("[")
            end = content.rfind("]") + 1
            if start >= 0 and end > start:
                scores = json.loads(content[start:end])
                while len(scores) < expected_count:
                    scores.append({"bullshit_score": 0.5})
                return scores[:expected_count]
            return [{"bullshit_score": 0.5}] * expected_count
        except (json.JSONDecodeError, IndexError) as e:
            logger.warning(f"Failed to parse scores response: {e}")
            return [{"bullshit_score": 0.5}] * expected_count

    def _parse_subclaims_response(self, response: Any) -> list[dict[str, Any]]:
        """Parse LLM response for subclaims."""
        try:
            content = response.content[0].text if response.content else ""
            start = content.find("[")
            end = content.rfind("]") + 1
            if start >= 0 and end > start:
                return json.loads(content[start:end])
            return []
        except (json.JSONDecodeError, IndexError) as e:
            logger.warning(f"Failed to parse subclaims response: {e}")
            return []

    # Mock methods for testing without LLM
    def _mock_identify_claims(self, text: str) -> list[dict[str, Any]]:
        """Generate mock claims for testing."""
        sentences = [s.strip() for s in text.split(".") if len(s.strip()) > 20]
        return [
            {
                "claim_text": s[:200],
                "claim_type": "factual",
                "source_role": "body",
                "speaker": None,
                "evidence_fragments": [],
            }
            for s in sentences[:3]
        ]

    def _mock_score_bullshit(self, claim_texts: list[str]) -> list[dict[str, Any]]:
        """Generate mock bullshit scores for testing."""
        import random

        return [
            {
                "bullshit_score": round(random.uniform(0.1, 3), 3),
                "component_scores": {"vagueness": 0.3, "unfalsifiable": 0.2},
                "evidence": {},
                "explanation": "Mock score for testing",
            }
            for _ in claim_texts
        ]

    def _mock_identify_subclaims(self, claim_text: str) -> list[dict[str, Any]]:
        """Generate mock subclaims for testing."""
        return [
            {
                "subclaim_text": claim_text,
                "subclaim_type": "factual",
                "ambiguity_flags": {},
                "verification_category": ["document"],
                "justification": "Atomic claim",
            }
        ]
