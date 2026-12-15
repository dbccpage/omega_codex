"""
--- yaml
title: interfaces
file_name: interfaces.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/database/interfaces.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from __future__ import annotations
from typing import Protocol, TypeVar, Generic, Iterable, Sequence, Optional, AsyncIterator

T = TypeVar("T")
TId = TypeVar("TId", bound=int | str)  # Allowing str for UUIDs

class IDbContext(Protocol):
    """Creates and manages DB sessions; never used outside DAL boundaries."""
    def session(self) -> AsyncIterator[any]:  # specific type checking can be relaxed here or imported if needed
        ...

class IUnitOfWork(Protocol):
    """Transaction boundary per use-case."""
    async def __aenter__(self) -> "IUnitOfWork": ...
    async def __aexit__(self, exc_type, exc, tb) -> None: ...
    async def commit(self) -> None: ...
    async def rollback(self) -> None: ...

class IReadRepository(Protocol, Generic[T, TId]):
    async def get_by_id(self, id_: TId) -> Optional[T]: ...
    async def list(self, limit: int = 1000) -> Sequence[T]: ...

class IWriteRepository(Protocol, Generic[T]):
    async def add(self, entity: T) -> None: ...
    async def add_many(self, entities: Iterable[T]) -> None: ...
    async def remove(self, entity: T) -> None: ...

class IRepository(IReadRepository[T, TId], IWriteRepository[T], Protocol, Generic[T, TId]):
    """Combined read/write repository contract."""
    ...
