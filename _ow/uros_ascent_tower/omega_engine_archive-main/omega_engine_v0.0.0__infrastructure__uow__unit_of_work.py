"""
--- yaml
title: unit_of_work
file_name: unit_of_work.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/uow/unit_of_work.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from contextlib import asynccontextmanager
from typing import AsyncIterator
from sqlalchemy.ext.asyncio import AsyncSession

class AsyncUnitOfWork:
    def __init__(self, session: AsyncSession):
        self.session = session
        self._in_tx = False

    @asynccontextmanager
    async def transaction(self) -> AsyncIterator["AsyncUnitOfWork"]:
        """
        Opens a transaction boundary for the duration of the context.
        """
        async with self.session.begin():
            self._in_tx = True
            try:
                yield self
            finally:
                self._in_tx = False

    async def commit(self):
        # Commit is implicit with session.begin() blocks, but exposed for clarity.
        await self.session.commit()

    async def rollback(self):
        await self.session.rollback()
