"""
--- yaml
title: skill_queries
file_name: skill_queries.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/read_models/skill_queries.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from typing import Sequence, TypedDict
from sqlalchemy import text
from sqlalchemy.ext.asyncio import AsyncSession

class SkillSummary(TypedDict):
    id: str  # UUID as string
    name: str
    slug: str
    description: str

async def list_skill_summaries(session: AsyncSession, limit: int = 100) -> Sequence[SkillSummary]:
    sql = text("""
        SELECT skill_id as id, name, slug, description
        FROM agents.skills
        ORDER BY created_at DESC
        LIMIT :limit
    """)
    rows = (await session.execute(sql, {"limit": limit})).mappings().all()
    # Convert rows to typed dicts; UUIDs might need explicit string conversion if driver returns UUID objects
    return [SkillSummary(id=str(r["id"]), name=r["name"], slug=r["slug"], description=r["description"]) for r in rows]
