"""
--- yaml
title: skill_repository
file_name: skill_repository.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/repositories/database/skill_repository.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from typing import Optional, Sequence
from sqlalchemy import select
from sqlalchemy.ext.asyncio import AsyncSession
from anomalon_kernel.infrastructure.repositories.database.base import SqlAlchemyRepository
from anomalon_kernel.domain.skills.metadata import Skill

class SkillRepository(SqlAlchemyRepository[Skill]):
    def __init__(self, session: AsyncSession) -> None:
        super().__init__(session, Skill)

    async def get_by_name(self, name: str) -> Optional[Skill]:
        res = await self.session.execute(select(Skill).where(Skill.name == name))
        return res.scalar_one_or_none()
    
    # Overriding get_by_id to be explicit about the PK field if generic lookups fail or purely for typing
    async def get_by_id(self, id_: any) -> Optional[Skill]:
        return await super().get_by_id(id_)

    async def get_delinquent(self, take: int = 50) -> Sequence[Skill]:
        res = await self.session.execute(
            select(Skill)
            # Example logic: skills not updated recently or flagged? 
            # Using placeholder 'autoskill' check from previous sample
            .where(Skill.name == 'autoskill')
            .order_by(Skill.updated_at.desc())
            .limit(take)
        )
        return res.scalars().all()
