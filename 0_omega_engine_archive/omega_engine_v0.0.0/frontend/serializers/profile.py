"""
--- yaml
title: profile
file_name: profile.py
file_location: ~/anomalon/anomalon_kernel/frontend/serializers/profile.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Profile-related serializers for API responses.

Functions for converting parsed profile data to API response dictionaries.
"""

from typing import List


def build_profile_dict(profile) -> dict:
    """Build profile dict from parsed profile.

    Args:
        profile: Parsed profile object (e.g., AFFProfile)

    Returns:
        Dict with profile data for API response
    """
    return {
        "username": profile.username,
        "display_name": profile.display_name,
        "claimed_age": profile.claimed_age,
        "claimed_gender": profile.claimed_gender,
        "claimed_location": profile.claimed_location,
        "marital_status": profile.marital_status,
        "headline": profile.headline,
        "bio_text": profile.bio_text,
        "member_since": profile.member_since,
        "last_visit": profile.last_visit,
        "photo_count": profile.photo_count,
        "has_verified_photos": profile.has_verified_photos,
        "external_handles": [
            {"platform": h.platform, "handle": h.handle, "source": h.source} for h in profile.external_handles
        ],
        "profile_url": profile.profile_url,
    }


def build_signals_list(detected_signals) -> List[dict]:
    """Build list of signal dicts from detected signals.

    Args:
        detected_signals: List of detected signal objects

    Returns:
        List of dicts with signal data for API response
    """
    return [
        {
            "signal_code": s.signal_code,
            "weight": s.warfare_contextight,
            "evidence": s.evidence,
            "confidence": s.confidence,
        }
        for s in detected_signals
    ]


def build_analysis_dict(analysis_result: dict) -> dict:
    """Build analysis dict from analysis result.

    Args:
        analysis_result: Dict with analysis results (p_scam, p_meeting, etc.)

    Returns:
        Dict with analysis data for API response
    """
    return {
        "p_scam": analysis_result["p_scam"],
        "p_meeting": analysis_result["p_meeting"],
        "percentage": analysis_result["percentage"],
        "recommendation": analysis_result["recommendation"],
        "signal_count": analysis_result["signal_count"],
    }
