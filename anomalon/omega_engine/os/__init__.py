"""Omega Engine Operating System host substrate.

Machine effects live here. Swarm occurrence lives in omega_engine_woland.stage.
AuthorityEffect: None.
"""

__all__ = ["adapters", "application", "domain", "entrypoints", "infrastructure", "sqlite_task_store"]


def sqlite_task_store():
    """A fresh in-process task store. AuthorityEffect: None."""
    from .infrastructure import SqliteTaskStore

    return SqliteTaskStore()
