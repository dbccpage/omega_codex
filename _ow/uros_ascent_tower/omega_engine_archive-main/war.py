"""
--- yaml
id: Λ350
title: war
file_name: war.py
file_location: ~/anomalon/anomalon_kernel/application/engines/
status: Kinetic
invariance_level: Tier 9
logic_system: Cognitive Defense
substrate: Python
---
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

from anomalon_kernel.domain.primitives.result import Failure, Result, Success


@dataclass(frozen=True)
class WarConfig:
    urgency_threshold: float = 0.5
    magic_gap_limit: float = 0.4

@dataclass(frozen=True)
class CognitiveThreat:
    threat_type: str # 'urgency', 'fomo', 'semiotic', 'salami'
    severity: float
    evidence: str

class WarEngine:
    """
    THE WAR ENGINE (The Immune System).
    Guards the Epistemic Integrity of the Kernel.
    """
    def __init__(self, config: WarConfig = WarConfig()):
        self.config = config

    def _scan_urgency(self, text: str) -> list[CognitiveThreat]:
        """Detects artificial time pressure (FOMO)."""
        triggers = [
            r"act now", r"limited time", r"don't miss out",
            r"only \d+ left", r"urgent", r"immediately"
        ]
        found = []
        for t in triggers:
            if re.search(t, text, re.IGNORECASE):
                found.append(CognitiveThreat("urgency", 0.8, f"Trigger found: '{t}'"))
        return found

    def _scan_semiotics(self, text: str) -> list[CognitiveThreat]:
        """Detects vague 'vibe-coding' vs hard facts."""
        vibe_words = ["visionary", "disruptive", "game-changing", "revolutionary", "synergy"]

        count = sum(1 for w in vibe_words if w in text.lower())
        if count > 3:
             return [CognitiveThreat("semiotic_seduction", 0.6, f"High Vibe Density: {count} buzzwords")]
        return []

    def _scan_topology(self, text: str) -> list[CognitiveThreat]:
        """
        THE COHOMOLOGY OF LIES.
        Calculates the Void Coefficient (Tau) based on claim commutativity.
        """
        # 1. Build Claim Graph (Mocking the NLP extraction for now)
        # In a real implementation, this uses NLP to extract (Subject, Predicate, Object) triples.
        # Here we simulate 'cycles' based on logical connectors and contradictions.

        void_coefficient = 0.0
        witnesses = []

        # Heuristic: "If X then Y" without "Because Z" suggests a missing logical leg (Open Loop)
        if "if " in text.lower() and "because" not in text.lower():
             void_coefficient += 0.2
             witnesses.append("Unclosed Implication Loop")

        # Heuristic: Circular definition (A is A)
        # Detect simple tautologies

        # Heuristic: Magic Gap (Claiming big result with small input)
        # Length of text vs Magnitude of claim words
        magnitude_words = ["million", "billion", "global", "universal", "infinite"]
        mag_score = sum(1 for w in magnitude_words if w in text.lower())
        if mag_score > 2 and len(text.split()) < 50:
            void_coefficient += 0.4
            witnesses.append(f"High Magnitude/Low Mass (Density: {mag_score}/{len(text.split())})")

        if void_coefficient > self.config.magic_gap_limit:
            return [CognitiveThreat(
                threat_type="topological_tear",
                severity=void_coefficient,
                evidence=f"Void Coefficient {void_coefficient}: {witnesses}"
            )]

        return []

    async def scan_signal(self, text: str) -> Result[str, list[CognitiveThreat]]:
        """
        Scans a text signal for Cognitive Threats.
        Returns Success(text) if clean, or Failure(threats) if infected.
        """
        threats = []

        # 1. THE SCYTHE (T0/1): Urgency & FOMO
        threats.extend(self._scan_urgency(text))

        # 2. THE HILBERT MAPPER (T2): Semiotic Seduction
        threats.extend(self._scan_semiotics(text))

        # 3. THE COHOMOLOGY ENGINE (T5): Topological Tears
        threats.extend(self._scan_topology(text))

        if threats:
            return Failure(threats)

        return Success(text)

    def purge_666(self, root_path: Path) -> list[str]:
        """
        THE GREAT PURGE.
        Recursively scans for files marked with the Mark of the Beast (666)
        and destroys them.

        Target: Files with 'mark_of_the_beast: 666' or 'status: 666' in YAML header.
        """
        destroyed = []
        import logging
        logger = logging.getLogger(__name__)

        if not root_path.exists():
            return []

        for file_path in root_path.rglob("*"):
            if not file_path.is_file():
                continue
            
            # Protect Woland and Retinue
            if file_path.name in {
                "woland.py", "behemoth.py", "azazello.py",
                "koroviev.py", "hella.py"
            }:
                continue

            try:
                # Read first 1kb for header
                header = file_path.read_text(encoding="utf-8", errors="replace")[:1024]
                if "mark_of_the_beast: 666" in header or "status: 666" in header:
                    try:
                        file_path.unlink()
                        destroyed.append(str(file_path))
                        logger.warning(f"WarEngine: Destroyed {file_path} (Mark of the Beast detected)")
                    except Exception as e:
                        logger.error(f"WarEngine: Failed to destroy {file_path}: {e}")

            except Exception:
                continue
        
        return destroyed
