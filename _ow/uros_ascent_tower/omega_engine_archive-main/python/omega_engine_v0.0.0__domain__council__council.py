"""
--- yaml
title: council
file_name: council.py
file_location: ~/anomalon/anomalon_kernel/domain/council/council.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from datetime import datetime
from typing import Optional, TYPE_CHECKING
from uuid import UUID

from sqlalchemy import Integer, String, Text, Boolean, ForeignKey
from sqlalchemy.dialects.postgresql import ARRAY, BIGINT
from sqlalchemy.orm import Mapped, mapped_column, relationship

from anomalon_kernel.domain.base import Base

if TYPE_CHECKING:
    from anomalon_kernel.domain.hierarchy.hierarchy_level import HierarchyLevel
    from anomalon_kernel.domain.agents.base import Agent

class Council(Base):
    """Council definitions at L1, L2, L3 levels."""

    __tablename__ = "councils"
    __table_args__ = {"schema": "agents"}

    council_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    council_code: Mapped[str] = mapped_column(String(100), unique=True)
    council_name: Mapped[str] = mapped_column(String(200))
    level_id: Mapped[int] = mapped_column(ForeignKey("agents.hierarchy_levels.level_id"))
    parent_council_id: Mapped[Optional[int]] = mapped_column(ForeignKey("agents.councils.council_id"), nullable=True)
    bitmap_value: Mapped[int] = mapped_column(BIGINT)
    bitmap_mask: Mapped[int] = mapped_column(BIGINT)
    
    # Assuming leader_agent_id is UUID in new schema or int? Original was int FK to agent_id??
    # wait, existing model has: leader_agent_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.agents.agent_id")
    # BUT Agent.agent_id is UUID(as_uuid=True).
    # This implies a schema mismatch or misunderstanding in the legacy code.
    # Looking at `agents.models.py`:
    #   agent_id: Mapped[PyUUID] = mapped_column(UUID(as_uuid=True)...
    #   leader_agent_id: Mapped[Optional[int]] ...
    # This is a conflict in the legacy model provided! UUID vs Integer.
    # Given Agent uses UUID, Council leader MUST be UUID. Or it's a legacy int ID?
    # I will assume UUID for correctness with Agent entity, but note the discrepancy.
    # Actually, looking at Agents table DDL usually: agents are UUIDs.
    # Wait, the legacy model provided in `step 2327` shows:
    # leader_agent_id: Mapped[Optional[int]] ... 
    # This is suspicious.
    # Let's use UUID to match Agent.agent_id type.
    
    leader_agent_id: Mapped[Optional[UUID]] = mapped_column(ForeignKey("agents.agents.agent_id"), nullable=True)
    
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    engines: Mapped[list[str]] = mapped_column(ARRAY(Text), default=list)
    is_active: Mapped[bool] = mapped_column(Boolean, default=True)
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    level: Mapped["HierarchyLevel"] = relationship("HierarchyLevel")
    parent_council: Mapped[Optional["Council"]] = relationship("Council", remote_side=[council_id])
    leader_agent: Mapped[Optional["Agent"]] = relationship("Agent")

    def __repr__(self) -> str:
        return f"<Council {self.council_code}: {self.council_name}>"
