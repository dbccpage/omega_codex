
from typing import AsyncIterator
from fastapi import Depends

# New DAL imports
from anomalon_kernel.infrastructure.database_contexts.db_context_postgres import PostgresContext as SqlAlchemyDbContext
from anomalon_kernel.infrastructure.database.uow import SqlAlchemyUnitOfWork
from anomalon_kernel.infrastructure.repositories.database.skill_repository import SkillRepository

# Instantiating global DbContext (pooled engine)
# In a real app we might use a lifespan dependency or singleton provider
_dbctx = SqlAlchemyDbContext()

async def uow_dep() -> AsyncIterator[SqlAlchemyUnitOfWork]:
    """
    Dependency that provides a Unit of Work with a managed session scope.
    Replacing previous infrastructure.uow usage.
    """
    async with _dbctx.session() as session:
        # Wrap session in UoW
        # The UoW context manager handles commit/rollback on exit
        uow = SqlAlchemyUnitOfWork(session)
        async with uow:
            yield uow

def skill_repo_dep(uow: SqlAlchemyUnitOfWork = Depends(uow_dep)) -> SkillRepository:
    """Dependency that provides a SkillRepository bound to the UoW session."""
    return SkillRepository(uow.session)
