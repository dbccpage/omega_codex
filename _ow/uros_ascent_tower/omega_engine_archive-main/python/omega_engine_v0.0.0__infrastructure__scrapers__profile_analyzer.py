"""
--- yaml
title: profile_analyzer
file_name: profile_analyzer.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/scrapers/profile_analyzer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Profile Analyzer for Scam Detection.

Analyzes scraped profile data to detect specific signals (e.g., external handles,
suspicious keywords, low photo count) and calculates a generic 'P(scam)' score.
"""

import logging
import re
from dataclasses import dataclass
from typing import Any, Dict, List

from anomalon_kernel.application.services.scrapers.aff_scraper import AFFProfile

log = logging.getLogger(__name__)


@dataclass
class DetectedSignal:
    """A specific risk signal detected on a profile."""

    signal_code: str
    weight: float
    evidence: str
    confidence: float = 1.0


class ProfileAnalyzer:
    """
    Analyzes dating profiles for scam indicators.

    Rules:
    - External handles (Snap/Tele/WhatsApp) -> High Risk
    - Low photo count (< 3) -> Medium Risk
    - Unverified photos -> Low Risk
    - Suspicious keywords -> Varies
    """

    def analyze_profile(self, profile: AFFProfile) -> List[DetectedSignal]:
        """Run all analysis rules on the profile."""
        signals: List[DetectedSignal] = []

        # 1. External Handles (The biggest red flag)
        if profile.external_handles:
            for handle in profile.external_handles:
                signals.append(
                    DetectedSignal(
                        signal_code="EXTERNAL_HANDLE",
                        weight=0.8,
                        evidence=f"Found {handle.platform} handle: {handle.handle} in {handle.source}",
                        confidence=1.0,
                    )
                )

        # 2. Photo Count
        if profile.photo_count == 0:
            signals.append(
                DetectedSignal(
                    signal_code="NO_PHOTOS",
                    weight=0.6,
                    evidence="Profile has 0 photos",
                )
            )
        elif profile.photo_count < 3:
            signals.append(
                DetectedSignal(
                    signal_code="LOW_PHOTO_COUNT",
                    weight=0.3,
                    evidence=f"Only {profile.photo_count} photos",
                )
            )

        # 3. Verified Status
        if not profile.has_verified_photos and profile.photo_count > 0:
            signals.append(
                DetectedSignal(
                    signal_code="UNVERIFIED",
                    weight=0.2,
                    evidence="Photos are not verified",
                )
            )

        # 4. Keyword Analysis
        suspicious_keywords = [
            (r"crypto", 0.7, "Crypto mention"),
            (r"invest", 0.6, "Investment mention"),
            (r"cash\s*app", 0.9, "CashApp mention"),
            (r"gift\s*card", 0.9, "Gift card mention"),
            (r"sugar", 0.5, "Sugar baby/daddy mention"),
        ]

        text_content = f"{profile.headline or ''} {profile.bio_text or ''}".lower()
        for pattern, weight, reason in suspicious_keywords:
            if re.search(pattern, text_content):
                signals.append(
                    DetectedSignal(
                        signal_code="SUSPICIOUS_KEYWORD",
                        weight=weight,
                        evidence=f"Found keyword: {reason}",
                    )
                )

        # 5. Age Anomalies
        if profile.claimed_age and (profile.claimed_age < 18 or profile.claimed_age > 80):
             signals.append(
                DetectedSignal(
                    signal_code="AGE_ANOMALY",
                    weight=0.3,
                    evidence=f"Unusual age: {profile.claimed_age}",
                )
            )

        return signals

    def calculate_initial_p_scam(self, signals: List[DetectedSignal]) -> Dict[str, Any]:
        """
        Calculate probability of scam (0.0 to 1.0) based on signals.
        Uses a naive cumulative probability model.
        """
        if not signals:
            return {
                "p_scam": 0.05,  # Baseline risk
                "p_meeting": 0.5,
                "percentage": "5%",
                "recommendation": "Proceed with caution",
                "signal_count": 0,
            }

        # Combine weights: P(Scam) = 1 - product(1 - weight for each signal)
        # This treats signals as independent probabilities of being a scam.
        non_scam_prob = 1.0
        for s in signals:
            non_scam_prob *= (1.0 - s.warfare_contextight)

        p_scam = 1.0 - non_scam_prob

        # Cap at 0.99
        p_scam = min(0.99, p_scam)

        # Recommendation logic
        if p_scam > 0.8:
            rec = "AVOID - Likely Scam"
        elif p_scam > 0.5:
            rec = "High Risk - Verify carefully"
        elif p_scam > 0.2:
            rec = "Moderate Risk"
        else:
            rec = "Low Risk"

        return {
            "p_scam": round(p_scam, 4),
            "p_meeting": round(1.0 - p_scam, 4),  # Inverse for now
            "percentage": f"{p_scam * 100:.1f}%",
            "recommendation": rec,
            "signal_count": len(signals),
        }
