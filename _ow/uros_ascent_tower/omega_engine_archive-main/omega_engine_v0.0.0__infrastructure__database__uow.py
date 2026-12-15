"""
--- yaml
title: uow
file_name: uow.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/database/uow.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from sqlalchemy.ext.asyncio import AsyncSession

class SqlAlchemyUnitOfWork:
    def __init__(self, session: AsyncSession) -> None:
        self.session = session
        self._tx = None

    async def __aenter__(self):
        self._tx = await self.session.begin()
        return self

    async def __aexit__(self, exc_type, exc, tb):
        if exc:
            await self.session.rollback()
        else:
            await self.session.commit()
        self._tx = None

    async def commit(self) -> None:
        await self.session.commit()

    async def rollback(self) -> None:
        await self.session.rollback()
