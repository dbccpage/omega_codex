"""
--- yaml
title: news_repository
file_name: news_repository.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/repositories/database/news_repository.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from datetime import datetime
from typing import Optional, Sequence

from sqlalchemy import select, update, text
from sqlalchemy.ext.asyncio import AsyncSession
from sqlalchemy.orm import selectinload

from anomalon_kernel.infrastructure.repositories.database.base import SqlAlchemyRepository
from anomalon_kernel.domain.news.text_blob import TextBlob
from anomalon_kernel.domain.news.claim import Claim
from anomalon_kernel.domain.news.claim_score import ClaimScore

from anomalon_kernel.domain.news.subclaim import Subclaim
from anomalon_kernel.domain.news.document import Document
from anomalon_kernel.domain.news.quote_mention import QuoteMention
from anomalon_kernel.domain.news.document_actor_mention import DocumentActorMention
from anomalon_kernel.domain.news.actor import Actor, ActorAlias
from sqlalchemy import func
from sqlalchemy import Uuid


class NewsRepository(SqlAlchemyRepository[TextBlob, int]):
    """
    Repository for News domain entities, focused on TextBlob processing.
    """
    def __init__(self, session: AsyncSession):
        super().__init__(session, TextBlob)

    async def get_next_pending_job(self) -> Optional[TextBlob]:
        """
        Acquire the next pending text_blob with FOR UPDATE SKIP LOCKED.
        Sets status to 'processing' and returns the entity.
        This operation should be committed immediately to release the DB lock 
        while maintaining the logical 'processing' lock.
        """
        # We need to construct a query that selects the next pending job
        # and locks it.
        stmt = (
            select(TextBlob)
            .where(TextBlob.status == 'pending')
            .order_by(TextBlob.created_at)
            .limit(1)
            .with_for_update(skip_locked=True)
        )
        
        result = await self.session.execute(stmt)
        job = result.scalar_one_or_none()
        
        if job:
            job.status = 'processing'
            # We don't commit here, the caller (UoW) does.
            # But to return the updated entity effectively "locked" logic-wise, 
            # the caller must commit this transaction.
            
        return job

    async def add_claims(self, claims: Sequence[Claim]) -> None:
        """batch add claims"""
        self.session.add_all(claims)

    async def add_claim_scores(self, scores: Sequence[ClaimScore]) -> None:
        """batch add claim scores"""
        self.session.add_all(scores)

    async def add_subclaims(self, subclaims: Sequence[Subclaim]) -> None:
        """batch add subclaims"""
        self.session.add_all(subclaims)

    async def mark_job_done(self, job_id: int) -> None:
        """Mark a job as done."""
        stmt = (
            update(TextBlob)
            .where(TextBlob.id == job_id)
            .values(status='done')
        )
        await self.session.execute(stmt)

    async def mark_job_failed(self, job_id: int, error_msg: str) -> None:
        """Mark a job as failed."""
        stmt = (
            update(TextBlob)
            .where(TextBlob.id == job_id)
            .values(
                status='error', 
                error_message=error_msg[:1000], # Truncate to fit
                last_error_at=datetime.utcnow(),
                retry_count=TextBlob.retry_count + 1
            )
        )
        await self.session.execute(stmt)

    async def get_next_pending_document(self) -> Optional[tuple[Document, str]]:
        """
        Acquire next pending Document for quote extraction.
        Returns (Document, text_content).
        """
        stmt = (
            select(Document, TextBlob.text2_html)
            .where(Document.is_processed == False)
            .join(TextBlob, TextBlob.site_scrape_url_id == Document.site_scrape_url_id)
            .order_by(Document.ingested_at)
            .limit(1)
            .with_for_update(skip_locked=True)
        )
        
        result = await self.session.execute(stmt)
        row = result.first()
        
        if row:
            # row is (Document, str)
            return row
            
        return None

    async def resolve_actor_by_name(self, name: str) -> Optional[Uuid]:
        """Find actor_id by name (alias or canonical)."""
        # 1. Alias match
        stmt = select(ActorAlias.actor_id).where(func.lower(ActorAlias.alias_text) == func.lower(name)).limit(1)
        res = await self.session.execute(stmt)
        actor_id = res.scalar_one_or_none()
        if actor_id:
            return actor_id
            
        # 2. Canonical match
        stmt2 = select(Actor.actor_id).where(func.lower(Actor.canonical_name) == func.lower(name)).limit(1)
        res2 = await self.session.execute(stmt2)
        return res2.scalar_one_or_none()

    async def add_quote_mentions(self, quotes: Sequence[QuoteMention]) -> None:
        self.session.add_all(quotes)

    async def add_actor_mentions(self, mentions: Sequence[DocumentActorMention]) -> None:
        self.session.add_all(mentions)

    async def mark_document_processed(self, doc_id: Uuid) -> None:
        stmt = (
            update(Document)
            .where(Document.document_id == doc_id)
            .values(is_processed=True)
        )
        await self.session.execute(stmt)

