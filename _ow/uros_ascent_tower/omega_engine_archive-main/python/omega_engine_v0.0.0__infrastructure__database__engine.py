"""
--- yaml
title: engine
file_name: engine.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/database/engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from sqlalchemy.ext.asyncio import AsyncEngine, create_async_engine, async_sessionmaker, AsyncSession
from sqlalchemy.pool import QueuePool
from anomalon_kernel.infrastructure.connections.db_connections import settings

engine: AsyncEngine = create_async_engine(
    settings.database_url,
    echo=settings.echo,
    pool_size=settings.pool_size,
    max_overflow=settings.max_overflow,
    future=True
)

SessionFactory = async_sessionmaker(
    bind=engine,
    expire_on_commit=False,
    autoflush=False,
    class_=AsyncSession
)
