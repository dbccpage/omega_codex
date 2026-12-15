"""
--- yaml
title: db
file_name: db.py
file_location: ~/anomalon/anomalon_kernel/domain/skills/db.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Skills Database Connection

Skills tables live in the agents schema (agents.skill_definitions, agents.agent_skills).
Uses the same database connection as the agents module.
"""

from contextlib import contextmanager

from backend.agents.db import SCHEMA, Base, get_agents_session, get_db, init_agents_db

# Re-export for backward compatibility
__all__ = ["SCHEMA", "Base", "get_skills_session", "skills_session", "get_db", "init_skills_db"]


def get_skills_session():
    """Get a new database session for skills (same as agents schema)."""
    return get_agents_session()


@contextmanager
def skills_session():
    """Context manager for skills database session.

    Usage:
        with skills_session() as db:
            skills = get_skills_by_agent_code(db, "backend")
    """
    db = get_agents_session()
    try:
        yield db
    finally:
        db.close()


def init_skills_db():
    """Initialize the skills database connection (same as agents)."""
    return init_agents_db()
