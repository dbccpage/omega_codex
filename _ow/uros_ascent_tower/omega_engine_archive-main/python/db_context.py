"""
--- yaml
title: db_context
file_name: db_context.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/database_contexts/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from contextlib import asynccontextmanager
from typing import AsyncIterator
from sqlalchemy.ext.asyncio import AsyncSession
from .engine import SessionFactory

@asynccontextmanager
async def db_session_scope() -> AsyncIterator[AsyncSession]:
    """
    Central async session scope. All code obtains sessions via this function;
    prevents ad-hoc session creation in endpoints or files.
    """
    session: AsyncSession = SessionFactory()
    try:
        yield session
    finally:
        await session.close()
