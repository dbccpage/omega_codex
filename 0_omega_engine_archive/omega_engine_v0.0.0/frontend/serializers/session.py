"""
--- yaml
title: session
file_name: session.py
file_location: ~/anomalon/anomalon_kernel/frontend/serializers/session.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Session-related serializers for API responses.

Functions for converting session ORM models to API response dictionaries.
"""

from typing import Optional


def format_signal(ss) -> dict:
    """Format a SessionSignal for API response.

    Args:
        ss: SessionSignal ORM object with related signal

    Returns:
        Dict with signal details for API response
    """
    return {
        "id": ss.id,
        "signal_code": ss.signal.signal_code,
        "signal_name": ss.signal.signal_name,
        "category": ss.signal.signal_category,
        "weight": float(ss.warfare_contextight_override or ss.signal.default_weight),
        "detected_at": ss.detected_at.isoformat(),
        "node_position": ss.node_position,
        "confidence": float(ss.confidence),
        "evidence": ss.evidence,
    }


def format_node(sn) -> dict:
    """Format a SessionNode for API response.

    Args:
        sn: SessionNode ORM object with related node

    Returns:
        Dict with node details for API response
    """
    return {
        "id": sn.id,
        "node_code": sn.node.node_code,
        "node_name": sn.node.node_name,
        "entered_at": sn.entered_at.isoformat(),
        "exited_at": sn.exited_at.isoformat() if sn.exited_at else None,
        "p_scam_at_entry": float(sn.p_scam_at_entry) if sn.p_scam_at_entry else None,
        "p_scam_at_exit": float(sn.p_scam_at_exit) if sn.p_scam_at_exit else None,
        "branch_taken": sn.branch_taken,
    }


def format_payment(p) -> dict:
    """Format a PaymentEvent for API response.

    Args:
        p: PaymentEvent ORM object

    Returns:
        Dict with payment details for API response
    """
    return {
        "id": p.payment_id,
        "amount": float(p.amount),
        "currency": p.currency,
        "method": p.payment_method,
        "detail": p.payment_detail,
        "datetime": p.payment_datetime.isoformat(),
        "response_type": p.response_type,
    }


def format_profile(prof) -> dict:
    """Format a ScrapedProfile for API response.

    Args:
        prof: ScrapedProfile ORM object

    Returns:
        Dict with profile details for API response
    """
    return {
        "profile_id": prof.profile_id,
        "username": prof.username,
        "platform": prof.platform,
        "display_name": prof.display_name,
        "claimed_age": prof.claimed_age,
        "claimed_gender": prof.claimed_gender,
        "claimed_location": prof.claimed_location,
        "status": prof.status,
        "profile_url": prof.profile_url,
        "last_seen_date": prof.last_seen_date.isoformat() if prof.last_seen_date else None,
        "initial_p_scam": float(prof.initial_p_scam) if prof.initial_p_scam else None,
    }


def decimal_to_float(value, default: float = 0.0) -> float:
    """Convert Decimal to float with default for None.

    Args:
        value: Decimal or None value
        default: Default value if None (defaults to 0.0)

    Returns:
        Float value or default
    """
    return float(value) if value is not None else default


def optional_decimal_to_float(value) -> Optional[float]:
    """Convert Decimal to float, returning None if value is None.

    Args:
        value: Decimal or None value

    Returns:
        Float value or None
    """
    return float(value) if value is not None else None
