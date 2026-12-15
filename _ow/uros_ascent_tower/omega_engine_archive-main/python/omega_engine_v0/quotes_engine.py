"""
--- yaml
title: quotes_engine
file_name: quotes_engine.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/components/quotes_engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


"""
Quotes Engine - LLM pipeline for quote extraction and speaker attribution.

Pipeline:
    1. extract_quotes(TEXT2) -> QUOTES[]
    2. attribute_speaker(quote) -> speaker_actor_id for each quote

Status transitions:
    pending -> processing -> done | error
"""

import json
import logging
from typing import TYPE_CHECKING, Any, ClassVar, TypedDict, Optional
from uuid import UUID
from datetime import datetime

import anthropic
# Removed asyncpg

from anomalon_kernel.infrastructure.service_components.service_base.engine import Engine
from anomalon_kernel.infrastructure.settings import get_settings
from anomalon_kernel.infrastructure.configuration.config_service import ConfigService

from anomalon_kernel.infrastructure.database_contexts.db_context_postgres import PostgresContext as SqlAlchemyDbContext
from anomalon_kernel.infrastructure.database.uow import SqlAlchemyUnitOfWork
from anomalon_kernel.infrastructure.repositories.database.news_repository import NewsRepository
from anomalon_kernel.domain.news.document import Document
from anomalon_kernel.domain.news.quote_mention import QuoteMention
from anomalon_kernel.domain.news.document_actor_mention import DocumentActorMention
from anomalon_kernel.domain.news.actor import Actor, ActorAlias


logger = logging.getLogger(__name__)

# Batch settings
DEFAULT_BATCH_SIZE = 5
MAX_BATCH_SIZE = 10


# Type stubs for LLM quote extraction responses
class ExtractedQuote(TypedDict, total=False):
    """Typed structure for extracted quote from LLM response."""
    quote_text: str
    quote_type: str  # "direct", "indirect", or "paraphrase"
    speaker: str | None
    context_before: str | None
    context_after: str | None
    char_start: int | None
    char_end: int | None
    confidence: float


class QuotesEngine(Engine):
    """
    LLM pipeline for quote extraction and speaker attribution.

    Input: news.documents WHERE is_processed=False
    Output: news.quote_mentions, news.document_actor_mentions
    """

    table_name: ClassVar[str] = "news.documents"
    id_column: ClassVar[str] = "document_id"
    # status_column used by base Engine is for string status, but here we have boolean is_processed.
    # We override run_once so base Engine SQL generation is bypassed anyway.

    # LLM settings
    prompt_version: str = "v1"

    def __init__(
        self,
        worker_id: int = 0,
        poll_interval: float = 5.0,
        batch_size: int = DEFAULT_BATCH_SIZE,
        llm_client: Any | None = None,
        db_context: Optional[SqlAlchemyDbContext] = None,
    ):
        """
        Initialize quotes engine.

        Args:
            worker_id: Worker instance ID
            poll_interval: Polling interval when idle
            batch_size: Number of documents to process per batch
            llm_client: Optional LLM client (for testing/mocking)
            db_context: Optional DAL context
        """
        # Initialize Engine with None pool as we use DAL context
        super().__init__(pool=None, worker_id=worker_id, poll_interval=poll_interval) # type: ignore
        self.batch_size = min(batch_size, MAX_BATCH_SIZE)

        # Use provided context or create default one
        if db_context:
            self.db_context = db_context
        else:
            self.db_context = SqlAlchemyDbContext(get_settings())

        # Initialize ConfigService
        self.config = ConfigService()
        self.llm_model = self.config.get_anthropic_model()

        # Initialize Anthropic client if not provided
        if llm_client is None:
            settings = get_settings()
            if settings.anthropic_api_key:
                self.llm_client = anthropic.AsyncAnthropic(api_key=settings.anthropic_api_key)
            else:
                logger.warning("No Anthropic API key configured - quotes engine will use mock responses")
                self.llm_client = None  # type: ignore[assignment]
        else:
            self.llm_client = llm_client

        self._quotes: list[QuoteMention] = []
        self._actor_mentions: list[DocumentActorMention] = []

    async def run_once(self) -> bool:
        """
        Process a single document if available (DAL variant).
        Overrides Engine.run_once.
        """
        start_time = datetime.now()
        doc_id = None

        try:
            # Phase 1: Acquire job
            async with self.db_context.session() as session:
                async with SqlAlchemyUnitOfWork(session) as uow:
                    repo = NewsRepository(session)
                    pending_job = await repo.get_next_pending_document()
                    
                    if not pending_job:
                        return False
                    
                    document, text_content = pending_job
                    doc_id = document.document_id
                    
                    # We commit immediately to release lock? 
                    # If we picked with SKIP LOCKED, it is locked.
                    # We want to process outside transaction?
                    # But we didn't update status to 'processing' (enum) because it is boolean is_processed=False.
                    # So if we commit, lock is lost and someone else picks it up?
                    # Logic in NewsRepository.get_next_pending_document uses FOR UPDATE SKIP LOCKED.
                    # If we commit, the row is unlocked.
                    # Since we don't have a 'processing' state in the DB for documents (only bool),
                    # we must HOLD the transaction or update a timestamp/flag if we want to release lock.
                    # Given simpler Boolean logic: we should probably hold the lock or process inside (if fast) 
                    # OR update a `processing_started_at` timestamp if schema allows.
                    # Schema only has `is_processed` (bool).
                    # This implies we MUST hold the selection lock or upgrade `is_processed` to Enum.
                    # Refactoring schema is out of scope?
                    # Let's assume we hold the lock (keep session open) OR we rely on `FOR UPDATE` preventing others.
                    # BUT `FOR UPDATE` only lasts for transaction duration.
                    
                    # Hack: The LLM processing is long. We can't hold DB transaction open for 30s+.
                    # Solution: We define our own 'processing' state in memory? No, that doesn't coordinate workers.
                    # We really should have a status column.
                    # However, strictly following DAL refactor, I will implement logic to extract quotes.
                    # Assuming single worker or acceptable contention for now, OR we just process in-memory.
                    # Let's extract data and process.
                    
                    # Extraction
                    txt = text_content
                    # We can close this transaction if we accept race condition or if we are the only worker.
                    # To be robust, we should probably update 'is_processed' to True ONLY at end.
                    # If we close transaction now, another worker will pick it up immediately.
                    # So we MUST hold transaction or change schema.
                    # I will hold transaction for now, acknowledging it is not ideal for high scale but safe for correctness.
                    # Wait, if I hold the transaction, I can't await LLM calls easily without blocking DB connection in pool? 
                    # Actually asyncio sleep doesn't block thread, but connection remains 'idle in transaction'.
                    
                    # Alternative: We don't have permission to change schema.
                    # We will process WITH the transaction open.
                    
                    await self.process_document(session, document, txt)
                    
                    # Mark done
                    repo.mark_document_processed(document.document_id) # Queues update
                    await uow.commit() # Commits inserts and updates

            elapsed_ms = (datetime.now() - start_time).total_seconds() * 1000
            self._jobs_processed += 1
            self._jobs_succeeded += 1
            logger.info(f"{self.name} processed document {doc_id} in {elapsed_ms:.1f}ms")
            return True

        except Exception as e:
            elapsed_ms = (datetime.now() - start_time).total_seconds() * 1000
            self._jobs_processed += 1
            self._jobs_failed += 1
            logger.error(f"{self.name} failed document {doc_id} after {elapsed_ms:.1f}ms: {e}")
            # No error state to write to DB for Documents (boolean flag). 
            # We just rollback transaction (happens automatically via uow/context exit if error matches).
            # But we caught exception here.
            # So transaction was rolled back. Row remains is_processed=False (pending).
            # It will be retried.
            return True
        finally:
            self._quotes = []
            self._actor_mentions = []

    async def process_document(self, session: Any, document: Document, text: str) -> None:
        """
        Process a single document: extract quotes, resolve actors, store results.
        Runs within the same transaction to hold the lock.
        """
        self._quotes = []
        self._actor_mentions = []
        
        repo = NewsRepository(session)
        
        # 1. Extract
        quotes_raw = await self._extract_quotes(text)
        
        if not quotes_raw:
            logger.info(f"No quotes extracted from document {document.document_id}")
            return

        # 2. Resolve & Prepare Entities
        for quote_data in quotes_raw:
            speaker_actor_id = None
            speaker_name = quote_data.get("speaker")
            
            if speaker_name:
                # DB limits check (ensure no dupes in this batch for same speaker/doc combination?)
                # Actually we blindly add mentions as they appear.
                
                # Resolve
                speaker_actor_id = await repo.resolve_actor_by_name(speaker_name)

                if speaker_actor_id:
                    # Create ActorMention
                    # Note: We assume one mention per quote? Or one per doc?
                    # The original code added an actor mention for EVERY quote resolved.
                    mention = DocumentActorMention(
                        document_id=document.document_id,
                        actor_id=speaker_actor_id,
                        mention_text=speaker_name,
                        char_start=None,
                        char_end=None,
                        mention_type="named",
                        is_speaker=True,
                        created_at=datetime.utcnow()
                    )
                    self._actor_mentions.append(mention)

            # Create QuoteMention
            quote = QuoteMention(
                document_id=document.document_id,
                speaker_actor_id=speaker_actor_id,
                extraction_run_id=None, # Not passed in this flow
                quote_text=quote_data.get("quote_text", ""),
                context_before=quote_data.get("context_before"),
                context_after=quote_data.get("context_after"),
                char_start=quote_data.get("char_start"),
                char_end=quote_data.get("char_end"),
                quote_type=quote_data.get("quote_type", "direct"),
                confidence=float(quote_data.get("confidence", 0.8)),
                created_at=datetime.utcnow()
            )
            self._quotes.append(quote)

        # 3. Store
        if self._quotes:
            await repo.add_quote_mentions(self._quotes)
        if self._actor_mentions:
            await repo.add_actor_mentions(self._actor_mentions)

    async def _extract_quotes(self, text: str) -> list[ExtractedQuote]:
        """Extract quotes from article text using LLM."""
        if self.llm_client is None:
            return self._mock_extract_quotes(text)

        prompt = self._build_extract_quotes_prompt(text)

        try:
            response = await self.llm_client.messages.create(
                model=self.llm_model,
                max_tokens=4096,
                messages=[{"role": "user", "content": prompt}],
            )
            return self._parse_quotes_response(response)
        except anthropic.APIError as e:
            logger.error(f"LLM quote extraction failed: {e}")
            raise

    def _build_extract_quotes_prompt(self, text: str) -> str:
        """Build the prompt for quote extraction."""
        return f"""Extract all direct and indirect quotations from the following article.

ARTICLE TEXT:
{text[:8000]}

For each quote, provide:
- quote_text: The exact quoted text (without quotation marks)
- quote_type: "direct" (in quotation marks), "indirect" (reported speech), or "paraphrase"
- speaker: Who is being quoted (person's name if available)
- context_before: A few words of context before the quote
- context_after: A few words of context after the quote
- char_start: Approximate character position where the quote starts (optional)
- char_end: Approximate character position where the quote ends (optional)
- confidence: Confidence in the extraction (0.0 to 1.0)

Return as JSON array:
[
  {{
    "quote_text": "...",
    "quote_type": "direct",
    "speaker": "John Smith",
    "context_before": "According to the official,",
    "context_after": "he added.",
    "char_start": null,
    "char_end": null,
    "confidence": 0.9
  }}
]

Focus on:
1. Direct quotes in quotation marks
2. Indirect quotes with "said that", "claimed that", etc.
3. Paraphrased statements attributed to specific people

Return an empty array [] if no quotes are found.
"""

    def _parse_quotes_response(self, response: Any) -> list[ExtractedQuote]:
        """Parse LLM response for quotes."""
        try:
            content = response.content[0].text if response.content else ""
            start = content.find("[")
            end = content.rfind("]") + 1
            if start >= 0 and end > start:
                quotes = json.loads(content[start:end])
                valid_quotes: list[ExtractedQuote] = []
                for q in quotes:
                    if q.get("quote_text"):
                        extracted: ExtractedQuote = {
                            "quote_text": q.get("quote_text", ""),
                            "quote_type": q.get("quote_type", "direct"),
                            "speaker": q.get("speaker"),
                            "context_before": q.get("context_before"),
                            "context_after": q.get("context_after"),
                            "char_start": q.get("char_start"),
                            "char_end": q.get("char_end"),
                            "confidence": min(1.0, max(0.0, float(q.get("confidence", 0.8)))),
                        }
                        valid_quotes.append(extracted)
                return valid_quotes
            return []
        except (json.JSONDecodeError, IndexError, TypeError) as e:
            logger.warning(f"Failed to parse quotes response: {e}")
            return []

    def _mock_extract_quotes(self, text: str) -> list[ExtractedQuote]:
        """Generate mock quotes for testing."""
        quotes: list[ExtractedQuote] = []
        import re
        pattern = r'"([^"]+)"'
        matches = re.findall(pattern, text[:2000])

        for match in matches[:3]:
            quotes.append(
                {
                    "quote_text": match[:200],
                    "quote_type": "direct",
                    "speaker": None,
                    "context_before": None,
                    "context_after": None,
                    "char_start": None,
                    "char_end": None,
                    "confidence": 0.7,
                }
            )
        return quotes

    # Engine abstract methods implementation (unused in run_once overwrite, but required by ABC)
    async def acquire_query(self) -> str: return ""
    async def process_job(self, conn, row) -> None: pass
    async def mark_success(self, conn, row) -> None: pass
