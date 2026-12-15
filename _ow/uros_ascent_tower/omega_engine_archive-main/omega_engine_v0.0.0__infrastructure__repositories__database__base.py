"""
--- yaml
title: base
file_name: base.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/repositories/database/base.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from typing import Generic, TypeVar, Optional, Sequence, Iterable
from sqlalchemy.ext.asyncio import AsyncSession
from sqlalchemy import select

T = TypeVar("T")
TId = TypeVar("TId")

class SqlAlchemyRepository(Generic[T, TId]):
    def __init__(self, session: AsyncSession, model: type[T]) -> None:
        self.session = session
        self.model = model

    async def get_by_id(self, id_: any) -> Optional[T]:
        # Assuming the PK is named 'id' or we inspect it. 
        # For simplicity in this scaffold, we rely on model.agent_id or model.skill_id checks in concrete repos
        # OR we can assume a convention. 
        # But generic implementation usually requires metadata inspection or strict naming.
        # Here we will try to find primary key dynamically or assume 'id'.
        # Better approach for generic: 
        res = await self.session.get(self.model, id_)
        return res

    async def list(self, limit: int = 1000) -> Sequence[T]:
        res = await self.session.execute(select(self.model).limit(limit))
        return res.scalars().all()

    async def add(self, entity: T) -> None:
        self.session.add(entity)

    async def add_many(self, entities: Iterable[T]) -> None:
        self.session.add_all(list(entities))

    async def remove(self, entity: T) -> None:
        await self.session.delete(entity)
