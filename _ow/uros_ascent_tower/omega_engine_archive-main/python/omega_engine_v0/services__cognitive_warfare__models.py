"""
--- yaml
title: models
file_name: models.py
file_location: ~/anomalon/anomalon_kernel/application/services/cognitive_warfare/models.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
SQLAlchemy models for the cognitive_warfare database.

Maps to the cognitive_exploits schema containing:
- detection_signals: Scam detection signal definitions
- biases: Cognitive bias catalog with exploitation ratings
- exploits: Manipulation techniques with H/F/D drive weights
- signal_component_mappings: Links signals to claim component scores

Note: Sprint 058 migrated from cog_exploits to cognitive_exploits schema
as part of schema consolidation. The cog_exploits schema was a duplicate.
"""

from datetime import datetime
from typing import Any, Optional

from sqlalchemy import Boolean, Float, Integer, String, Text
from sqlalchemy.dialects.postgresql import JSONB
from sqlalchemy.orm import DeclarativeBase, Mapped, mapped_column


class Base(DeclarativeBase):
    """Base class for cognitive_warfare models."""


class DetectionSignal(Base):
    """
    Detection signal definition for scam/manipulation identification.

    Signals are categorized indicators that contribute to P(scam) calculation
    and can map to claim component scores for bullshit detection.
    """

    __tablename__ = "detection_signals"
    __table_args__ = {"schema": "cognitive_exploits"}

    id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    signal_code: Mapped[str] = mapped_column(String(50), unique=True, index=True)
    signal_name: Mapped[str] = mapped_column(String(200))
    category: Mapped[str] = mapped_column(String(50), index=True)
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Detection metadata
    default_weight: Mapped[float] = mapped_column(Float, default=0.1)
    severity: Mapped[Optional[str]] = mapped_column(String(20), nullable=True)
    detection_patterns: Mapped[Optional[list[Any]]] = mapped_column(JSONB, nullable=True)
    detection_keywords: Mapped[Optional[list[Any]]] = mapped_column(JSONB, nullable=True)

    # Status
    is_active: Mapped[bool] = mapped_column(Boolean, default=True)
    source: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)

    # Timestamps
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(default=datetime.utcnow, onupdate=datetime.utcnow)

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "id": self.id,
            "signal_code": self.signal_code,
            "signal_name": self.signal_name,
            "category": self.category,
            "description": self.description,
            "default_weight": self.default_weight,
            "severity": self.severity,
            "detection_patterns": self.detection_patterns,
            "detection_keywords": self.detection_keywords,
            "is_active": self.is_active,
            "source": self.source,
        }


class Bias(Base):
    """
    Cognitive bias catalog entry.

    Tracks biases with exploitation difficulty and defense difficulty ratings.
    Used to understand psychological vulnerabilities in manipulation detection.
    """

    __tablename__ = "biases"
    __table_args__ = {"schema": "cognitive_exploits"}

    id: Mapped[int] = mapped_column("bias_id", Integer, primary_key=True, autoincrement=True)
    bias_name: Mapped[str] = mapped_column(String(100))
    bias_category: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Psychological basis
    psychological_mechanism: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    evolutionary_origin: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Exploitation metrics (1-10 scale)
    exploitation_difficulty: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    defense_difficulty: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    prevalence_score: Mapped[Optional[float]] = mapped_column(Float, nullable=True)

    # Computational models
    computational_model: Mapped[Optional[str]] = mapped_column(String(500), nullable=True)

    # Research provenance
    discovered_by: Mapped[Optional[str]] = mapped_column(String(200), nullable=True)
    discovery_year: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)

    # Category FK
    bias_category_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)

    # Timestamps
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "id": self.id,
            "bias_name": self.bias_name,
            "category": self.bias_category,
            "description": self.description,
            "exploitation_difficulty": self.exploitation_difficulty,
            "defense_difficulty": self.defense_difficulty,
            "psychological_mechanism": self.psychological_mechanism,
            "prevalence_score": self.prevalence_score,
        }


class Exploit(Base):
    """
    Manipulation technique with H/F/D drive weights.

    H/F/D = Hunger/Fear/Desire - the primary emotional drivers exploited
    in manipulation and scam scenarios.
    """

    __tablename__ = "exploits"
    __table_args__ = {"schema": "cognitive_exploits"}

    id: Mapped[int] = mapped_column("exploit_id", Integer, primary_key=True, autoincrement=True)
    name: Mapped[str] = mapped_column(String(120))
    summary: Mapped[Optional[str]] = mapped_column(String(800), nullable=True)
    category_taxonomy_term_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    mechanism_taxonomy_term_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)

    # H/F/D drive weights (0.0 - 1.0)
    hunger_weight: Mapped[Optional[float]] = mapped_column("drive_hunger", Float, nullable=True)
    fear_weight: Mapped[Optional[float]] = mapped_column("drive_fear", Float, nullable=True)
    desire_weight: Mapped[Optional[float]] = mapped_column("drive_desire", Float, nullable=True)
    drive_magnitude: Mapped[Optional[float]] = mapped_column(Float, nullable=True)
    dominant_drive: Mapped[Optional[str]] = mapped_column(String(1), nullable=True)

    # Effectiveness and difficulty metrics
    effectiveness_rating: Mapped[Optional[float]] = mapped_column(Float, nullable=True)
    detection_difficulty: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    defense_difficulty: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)

    # Cognitive targeting
    cognitive_system_targeted: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)

    # Completeness tracking
    is_placeholder: Mapped[bool] = mapped_column(Boolean, default=False)
    is_complete: Mapped[bool] = mapped_column(Boolean, default=False)
    completeness_score: Mapped[Optional[float]] = mapped_column(Float, nullable=True)

    # Status
    normative_status: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Timestamps
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "id": self.id,
            "exploit_name": self.name,
            "description": self.summary,
            "hunger_weight": self.hunger_weight or 0.0,
            "fear_weight": self.fear_weight or 0.0,
            "desire_weight": self.desire_weight or 0.0,
            "drive_magnitude": self.drive_magnitude,
            "dominant_drive": self.dominant_drive,
            "effectiveness_rating": self.effectiveness_rating,
            "detection_difficulty": self.detection_difficulty,
            "defense_difficulty": self.defense_difficulty,
            "is_complete": self.is_complete,
        }


class SignalComponentMapping(Base):
    """
    Mapping between detection signals and claim component score dimensions.

    Links detection signals to bullshit score components:
    - vagueness
    - unfalsifiable
    - authority_appeal
    - emotional_manipulation
    - jargon_overload
    """

    __tablename__ = "signal_component_mappings"
    __table_args__ = {"schema": "cognitive_exploits"}

    id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    signal_code: Mapped[str] = mapped_column(String(50), index=True)
    component_dimension: Mapped[str] = mapped_column(String(50), index=True)

    # Mapping metadata
    weight: Mapped[float] = mapped_column(Float, default=1.0)
    rationale: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Status
    is_active: Mapped[bool] = mapped_column(Boolean, default=True)

    # Timestamps
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "id": self.id,
            "signal_code": self.signal_code,
            "component_dimension": self.component_dimension,
            "weight": self.warfare_contextight,
            "rationale": self.rationale,
            "is_active": self.is_active,
        }
