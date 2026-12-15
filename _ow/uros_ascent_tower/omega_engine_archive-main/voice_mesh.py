"""
--- yaml
title: voice_mesh
file_name: voice_mesh.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

VOICE MESH: CHARACTER-TO-VOICE MAPPING
=======================================

Maps each CosmicTier to an ElevenLabs voice configuration.
The mesh is the typed contract between the narrative layer
and the audio synthesis pipeline.

Sprint 157 / SAGA-005 — Story Engine foundation.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final

from anomalon_kernel.domain.invariants.cosmology import CosmicTier


@dataclass(frozen=True, slots=True)
class VoiceConfig:
    """ElevenLabs voice configuration for a single character.

    Attributes
    ----------
    voice_id:
        ElevenLabs voice ID string.
    voice_name:
        Human-readable display name for the voice.
    tier:
        Which CosmicTier this voice represents.
    stability:
        ElevenLabs stability parameter (0.0–1.0). Higher = more consistent.
    similarity_boost:
        ElevenLabs similarity_boost parameter (0.0–1.0). Higher = closer to original.
    tone_register:
        Narrative tone descriptor used by DialogueGenerator for stage directions.
    """

    voice_id: str
    voice_name: str
    tier: CosmicTier
    stability: float
    similarity_boost: float
    tone_register: str


# ElevenLabs stock voice IDs (public voices, no cloning required)
VOICE_MESH: Final[dict[CosmicTier, VoiceConfig]] = {
    CosmicTier.THE_PIT: VoiceConfig(
        voice_id="pNInz6obpgDQGcFmaJgB",
        voice_name="Adam",
        tier=CosmicTier.THE_PIT,
        stability=0.9,
        similarity_boost=0.8,
        tone_register="precise_craftsman",
    ),
    CosmicTier.HELLA: VoiceConfig(
        voice_id="jBpfuIE2acCO8z3wKNLl",
        voice_name="Gigi",
        tier=CosmicTier.HELLA,
        stability=0.3,
        similarity_boost=0.9,
        tone_register="cold_gatekeeper",
    ),
    CosmicTier.BEHEMOTH: VoiceConfig(
        voice_id="ODq5zmih8GrVes37Dizd",
        voice_name="Patrick",
        tier=CosmicTier.BEHEMOTH,
        stability=0.4,
        similarity_boost=0.7,
        tone_register="mischievous_trickster",
    ),
    CosmicTier.KOROVIEV: VoiceConfig(
        voice_id="ZQe5CZNOzWyzPSCn5a3c",
        voice_name="James",
        tier=CosmicTier.KOROVIEV,
        stability=0.5,
        similarity_boost=0.8,
        tone_register="sardonic_bureaucrat",
    ),
    CosmicTier.AZAZELLO: VoiceConfig(
        voice_id="bVMeCyTHy58xNoL34h3p",
        voice_name="Jeremy",
        tier=CosmicTier.AZAZELLO,
        stability=0.6,
        similarity_boost=0.85,
        tone_register="terse_enforcer",
    ),
    CosmicTier.WOLAND: VoiceConfig(
        voice_id="21m00Tcm4TlvDq8ikWAM",
        voice_name="Rachel",
        tier=CosmicTier.WOLAND,
        stability=0.7,
        similarity_boost=0.9,
        tone_register="cold_authority",
    ),
    CosmicTier.MARGARITA: VoiceConfig(
        voice_id="EXAVITQu4vr4xnSDxMaL",
        voice_name="Bella",
        tier=CosmicTier.MARGARITA,
        stability=0.6,
        similarity_boost=0.85,
        tone_register="fierce_devotion",
    ),
    CosmicTier.YESHUA: VoiceConfig(
        voice_id="ErXwobaYiN019PkySvjV",
        voice_name="Antoni",
        tier=CosmicTier.YESHUA,
        stability=0.8,
        similarity_boost=0.9,
        tone_register="gentle_truth",
    ),
    CosmicTier.GOD: VoiceConfig(
        voice_id="VR6AewLTigWG4xSOukaG",
        voice_name="Arnold",
        tier=CosmicTier.GOD,
        stability=1.0,
        similarity_boost=1.0,
        tone_register="absolute_silence",
    ),
    CosmicTier.ANOMALON: VoiceConfig(
        voice_id="",
        voice_name="Emergence",
        tier=CosmicTier.ANOMALON,
        stability=0.0,
        similarity_boost=0.0,
        tone_register="unknowable",
    ),
}


def get_voice(tier: CosmicTier) -> VoiceConfig:
    """Retrieve VoiceConfig for a given tier. Raises KeyError if unmapped."""
    return VOICE_MESH[tier]


__all__ = [
    "VoiceConfig",
    "VOICE_MESH",
    "get_voice",
]
