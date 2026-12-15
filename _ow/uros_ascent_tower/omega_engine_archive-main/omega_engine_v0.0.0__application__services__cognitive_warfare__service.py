"""
--- yaml
title: service
file_name: service.py
file_location: ~/anomalon/anomalon_kernel/application/services/cognitive_warfare/service.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Cognitive Warfare Service Layer.

Provides query methods for accessing cognitive_warfare database data:
- Detection signals for scam identification
- Cognitive biases with exploitation/defense ratings
- Exploit patterns with H/F/D drive weights (Hunger/Fear/Desire)
- Signal-to-component mappings for claim scoring
"""

import logging
from typing import Any, Optional

from sqlalchemy import select
from sqlalchemy.orm import Session

from anomalon_kernel.application.services.cognitive_warfare.models import (
    Bias,
    DetectionSignal,
    Exploit,
    SignalComponentMapping,
)

logger = logging.getLogger(__name__)


class CognitiveWarfareService:
    """
    Service for querying cognitive_warfare database.

    Provides methods to retrieve detection signals, biases, exploits,
    and their relationships for use in scam detection and claim scoring.

    Usage:
        from anomalon_kernel.infrastructure.connections.db_connections import get_database_registry

        registry = get_database_registry()
        with registry.get_session("cognitive_warfare") as db:
            svc = CognitiveWarfareService(db)
            signals = svc.get_detection_signals()
    """

    def __init__(self, session: Session):
        """
        Initialize service with database session.

        Args:
            session: SQLAlchemy session for cognitive_warfare database
        """
        self._session = session

    def get_detection_signals(self, active_only: bool = True) -> list[DetectionSignal]:
        """
        Get all detection signals.

        Args:
            active_only: If True, only return active signals

        Returns:
            List of DetectionSignal objects
        """
        stmt = select(DetectionSignal)
        if active_only:
            stmt = stmt.where(DetectionSignal.is_active == True)  # noqa: E712
        stmt = stmt.order_by(DetectionSignal.category, DetectionSignal.signal_code)

        result = self._session.execute(stmt)
        return list(result.scalars().all())

    def get_biases(self) -> list[Bias]:
        """
        Get all cognitive biases.

        Returns:
            List of Bias objects
        """
        stmt = select(Bias).order_by(Bias.bias_category, Bias.bias_name)

        result = self._session.execute(stmt)
        return list(result.scalars().all())

    def get_signal_by_code(self, code: str) -> Optional[DetectionSignal]:
        """
        Lookup a single detection signal by code.

        Args:
            code: Signal code (e.g., "CELEBRITY_CLAIM")

        Returns:
            DetectionSignal object or None if not found
        """
        stmt = select(DetectionSignal).where(DetectionSignal.signal_code == code)
        result = self._session.execute(stmt)
        return result.scalar_one_or_none()

    def get_bias_by_id(self, bias_id: int) -> Optional[Bias]:
        """
        Lookup a single cognitive bias by ID.

        Args:
            bias_id: Bias ID

        Returns:
            Bias object or None if not found
        """
        stmt = select(Bias).where(Bias.id == bias_id)
        result = self._session.execute(stmt)
        return result.scalar_one_or_none()

    def get_bias_by_name(self, name: str) -> Optional[Bias]:
        """
        Lookup a single cognitive bias by name.

        Args:
            name: Bias name (e.g., "Anchoring Bias")

        Returns:
            Bias object or None if not found
        """
        stmt = select(Bias).where(Bias.bias_name == name)
        result = self._session.execute(stmt)
        return result.scalar_one_or_none()

    def get_exploits_for_signal(self, signal_code: str) -> list[Exploit]:
        """
        Get exploits related to a detection signal.

        Note: The current schema doesn't have direct signal-exploit linkage.
        Returns top complete exploits as a fallback.

        Args:
            signal_code: Signal code (currently unused - future FK linkage)

        Returns:
            List of complete Exploit objects
        """
        # TODO: Add signal_exploit_mappings table to link signals to exploits
        # For now, return top complete exploits
        stmt = (
            select(Exploit)
            .where(Exploit.is_complete == True)  # noqa: E712
            .order_by(Exploit.effectiveness_rating.desc().nulls_last())
            .limit(5)
        )

        result = self._session.execute(stmt)
        return list(result.scalars().all())

    def get_exploit_by_id(self, exploit_id: int) -> Optional[Exploit]:
        """
        Lookup a single exploit by ID.

        Args:
            exploit_id: Exploit ID

        Returns:
            Exploit object or None if not found
        """
        stmt = select(Exploit).where(Exploit.id == exploit_id)
        result = self._session.execute(stmt)
        return result.scalar_one_or_none()

    def get_exploit_by_name(self, name: str) -> Optional[Exploit]:
        """
        Lookup a single exploit by name.

        Args:
            name: Exploit name

        Returns:
            Exploit object or None if not found
        """
        stmt = select(Exploit).where(Exploit.name == name)
        result = self._session.execute(stmt)
        return result.scalar_one_or_none()

    def get_signals_by_category(self, category: str) -> list[DetectionSignal]:
        """
        Get all signals in a category.

        Args:
            category: Category name (e.g., "contact", "identity", "linguistic")

        Returns:
            List of DetectionSignal objects in the category
        """
        stmt = (
            select(DetectionSignal)
            .where(DetectionSignal.is_active == True)  # noqa: E712
            .where(DetectionSignal.category == category)
            .order_by(DetectionSignal.signal_code)
        )

        result = self._session.execute(stmt)
        return list(result.scalars().all())

    def get_signal_component_mappings(self, signal_code: Optional[str] = None) -> list[SignalComponentMapping]:
        """
        Get signal-to-component score mappings.

        Args:
            signal_code: Optional filter by signal code

        Returns:
            List of SignalComponentMapping objects
        """
        stmt = select(SignalComponentMapping).where(
            SignalComponentMapping.is_active == True  # noqa: E712
        )
        if signal_code:
            stmt = stmt.where(SignalComponentMapping.signal_code == signal_code)

        result = self._session.execute(stmt)
        return list(result.scalars().all())

    def get_component_dimension_mappings(self, dimension: str) -> list[SignalComponentMapping]:
        """
        Get all signal mappings for a component dimension.

        Args:
            dimension: Component dimension (e.g., "vagueness", "authority_appeal")

        Returns:
            List of SignalComponentMapping objects for the dimension
        """
        stmt = (
            select(SignalComponentMapping)
            .where(SignalComponentMapping.is_active == True)  # noqa: E712
            .where(SignalComponentMapping.component_dimension == dimension)
        )

        result = self._session.execute(stmt)
        return list(result.scalars().all())

    def get_cognitive_context_for_claim(self, detected_signals: list[str]) -> dict[str, Any]:
        """
        Build cognitive context for LLM prompt enrichment.

        Given a list of detected signal codes, returns context about:
        - Signal descriptions and weights
        - Related exploits and their H/F/D weights (Hunger/Fear/Desire)
        - Target biases being exploited
        - Component dimension mappings

        Args:
            detected_signals: List of signal codes detected in content

        Returns:
            Dictionary with cognitive warfare context
        """
        context: dict[str, Any] = {
            "signals": [],
            "exploits": [],
            "biases": [],
            "component_mappings": [],
        }

        signal_codes_seen: set[str] = set()
        exploit_ids_seen: set[int] = set()

        for code in detected_signals:
            signal = self.get_signal_by_code(code)
            if signal:
                context["signals"].append(signal.to_dict())
                signal_codes_seen.add(code)

                # Get related exploits (currently returns top complete exploits)
                exploits = self.get_exploits_for_signal(code)
                for exploit in exploits:
                    if exploit.id not in exploit_ids_seen:
                        context["exploits"].append(exploit.to_dict())
                        exploit_ids_seen.add(exploit.id)

                # Get component mappings
                mappings = self.get_signal_component_mappings(code)
                for mapping in mappings:
                    context["component_mappings"].append(mapping.to_dict())

        return context

    def detect_signals_in_text(self, text: str, active_only: bool = True) -> list[DetectionSignal]:
        """
        Scan text for detection signals (primitive keyword matching).
        
        Args:
            text: Content to scan.
            active_only: Only use active signals.
            
        Returns:
            List of detected DetectionSignal objects.
        """
        signals = self.get_detection_signals(active_only=active_only)
        detected = []
        text_lower = text.lower()

        for sig in signals:
            keywords = sig.detection_keywords or []
            # patterns = sig.detection_patterns or [] # Future: regex

            for kw in keywords:
                if kw and str(kw).lower() in text_lower:
                    detected.append(sig)
                    break
        return detected
