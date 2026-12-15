"""
--- yaml
title: tool_adapter
file_name: tool_adapter.py
file_location: ~/anomalon/anomalon_kernel/application/adapters/llm_tools/tool_adapter.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from typing import Any
import importlib

# New DAL imports
from anomalon_kernel.infrastructure.database.uow import SqlAlchemyUnitOfWork
from anomalon_kernel.infrastructure.repositories.database.skill_repository import SkillRepository
from anomalon_kernel.infrastructure.read_models.skill_queries import list_skill_summaries

class LlmToolAdapter:
    def __init__(self, uow: SqlAlchemyUnitOfWork):
        self.uow = uow
        # Map repository names to instantiated repositories with current session
        self.repo_map = {
            "SkillRepository": SkillRepository(self.uow.session),
        }
        # Map query functions
        self.query_map = {
            "list_skill_summaries": list_skill_summaries,
        }

    async def call(self, target: str, method: str = None, **kwargs) -> Any:
        """
        Execute a allowed operation.
        target: Repo Name or Query Service Function Name
        method: Method name if target is a repo
        """
        if target in self.repo_map:
            if not method:
                 raise ValueError(f"Method name required for repository target {target}")
            repo = self.repo_map[target]
            func = getattr(repo, method, None)
            if not func:
                raise ValueError(f"Method {method} not allowed or found on {target}")
            
            # Additional validation against manifest could go here
            return await func(**kwargs)

        if target in self.query_map:
            func = self.query_map[target]
            # Queries usually take session as first argument
            return await func(self.uow.session, **kwargs)

        raise ValueError(f"Target {target} not allowed")
