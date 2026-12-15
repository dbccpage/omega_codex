"""
--- yaml
title: magic_gap
file_name: magic.py
file_location: ~/anomalon/anomalon_kernel/invariant/
status: Tier 2 (Hilbert)
invariance_level: Quantum-Like
logic_system: Stabilizer Entropy / Magic State Distillation
substrate: Python
---

LAMBDA 401: THE MAGIC GAP
=========================

Calculates the "Magic Gap" (M_gap) of a claim.
M_gap measures the distance between the Claim's asserted complexity and its
extrinsic evidentiary support.

Formula:
    M_gap = I_intrinsic / (I_intrinsic + S_extrinsic)

Where:
    I_intrinsic: Complexity of the claim (Self-assertion). High for "100%", "Perfect".
    S_extrinsic: Support from external world. Low for "Claims", High for "Data".

Threshold:
    M_gap > 0.4 => Potential Bullshit (Magic State).
    M_gap > 0.7 => Total Hallucination.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class MagicMetrics:
    intrinsic_complexity: float
    extrinsic_support: float
    magic_gap: float
    verdict: str

def calculate_intrinsic_complexity(claim_text: str) -> float:
    """
    Heuristic for I_intrinsic.
    High complexity:
    - Absolutes (100%, 0%, Always, Never).
    - Causality assertions (Resulted in, Caused).
    - Future tense (Will be).
    """
    score = 0.5 # Baseline entropy

    # Absolutes drive complexity up (hard to stabilize)
    if "100%" in claim_text or "0%" in claim_text:
        score += 0.3
    if "always" in claim_text.lower() or "never" in claim_text.lower():
        score += 0.2

    # Strong causality assertions
    if "resulted in" in claim_text.lower() or "caused" in claim_text.lower():
        score += 0.1

    return min(1.0, score)

def calculate_extrinsic_support(claim_metadata: dict) -> float:
    """
    Heuristic for S_extrinsic.
    In a real system, this queries the Vector DB for supporting evidence.
    Here strictly heuristic based on metadata/phrasing.
    """
    score = 0.4 # Baseline info (Low per example)

    # "Claims" vs "Shows"
    text = claim_metadata.get("text", "").lower()
    if "claim" in text or "say" in text:
        score -= 0.1
    if "data shows" in text or "study confirms" in text:
        score += 0.2

    # Source tier (if available)
    # Tier 1 = +0.3, Tier 4 = -0.1

    return max(0.1, score)

def calculate_magic_gap(claim_text: str, metadata: dict = None) -> MagicMetrics:
    """
    Calculates M_gap.
    """
    if metadata is None:
        metadata = {"text": claim_text}
    else:
        metadata["text"] = claim_text # Ensure text is present

    i_val = calculate_intrinsic_complexity(claim_text)
    s_val = calculate_extrinsic_support(metadata)

    # M_gap = I / (I + S)
    m_gap = i_val / (i_val + s_val)

    verdict = "Stabilizer State"
    if m_gap > 0.4:
        verdict = "Magic State (Bullshit)"

    return MagicMetrics(
        intrinsic_complexity=i_val,
        extrinsic_support=s_val,
        magic_gap=m_gap,
        verdict=verdict
    )
