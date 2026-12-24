"""
--- yaml
title: voice_cloner
file_name: voice_cloner.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 5
logic_system: Functor (Lift)
substrate: Python
---

VOICE CLONER: ELEVENLABS VOICE LAB API
========================================

Clones custom voices via the ElevenLabs Voice Lab API so each character
can have a unique voice beyond stock offerings. Graceful degradation
through a hierarchy of failure modes.

Sprint 158 / SAGA-005 — STORY-158-006.
"""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path
from typing import Final

import httpx
import structlog

from anomalon_kernel.domain.invariants.cosmology import CosmicTier
from anomalon_kernel.frontend.ui.voice_mesh import VOICE_MESH, VoiceConfig

logger = structlog.get_logger(__name__)

ELEVENLABS_KEY_ENV = "ELEVENLABS_API_KEY"
ELEVEN_LABS_KEY_ENV = "ELEVEN_LABS_API_KEY"
ELEVENLABS_API_BASE: Final = "https://api.elevenlabs.io/v1"


def _elevenlabs_api_key() -> str:
    return (os.getenv(ELEVENLABS_KEY_ENV) or os.getenv(ELEVEN_LABS_KEY_ENV) or "").strip()


@dataclass(frozen=True, slots=True)
class CloneResult:
    """Result of a voice cloning attempt.

    Attributes
    ----------
    success:
        Whether cloning succeeded.
    voice_id:
        The new voice ID if successful, empty string otherwise.
    name:
        The name assigned to the cloned voice.
    error:
        Error description if cloning failed.
    """

    success: bool
    voice_id: str
    name: str
    error: str = ""


class VoiceCloner:
    """Clones voices via the ElevenLabs Voice Lab API.

    Graceful degradation hierarchy:
    1. api_key_missing — no API key set
    2. plan_insufficient — 403 from API (plan doesn't support cloning)
    3. samples_not_found — sample audio files don't exist
    4. api_error — other API errors
    """

    async def clone_voice(
        self,
        name: str,
        description: str,
        sample_paths: list[str | Path],
    ) -> CloneResult:
        """Clone a voice from audio samples.

        Parameters
        ----------
        name:
            Display name for the cloned voice.
        description:
            Description of the voice characteristics.
        sample_paths:
            Paths to audio sample files (.mp3, .wav, etc.).

        Returns
        -------
        CloneResult:
            Success with new voice_id, or failure with error description.
        """
        api_key = _elevenlabs_api_key()
        if not api_key:
            return CloneResult(success=False, voice_id="", name=name, error="api_key_missing")

        # Validate sample files exist
        resolved_paths: list[Path] = []
        for sp in sample_paths:
            p = Path(sp)
            if not p.exists():
                return CloneResult(
                    success=False, voice_id="", name=name,
                    error=f"samples_not_found: {p}",
                )
            resolved_paths.append(p)

        if not resolved_paths:
            return CloneResult(
                success=False, voice_id="", name=name,
                error="samples_not_found: no sample paths provided",
            )

        url = f"{ELEVENLABS_API_BASE}/voices/add"
        try:
            files = [
                ("files", (p.name, p.read_bytes(), "audio/mpeg"))
                for p in resolved_paths
            ]
            async with httpx.AsyncClient(timeout=120.0) as client:
                response = await client.post(
                    url,
                    data={"name": name, "description": description},
                    files=files,
                    headers={"xi-api-key": api_key},
                )

            if response.status_code == 403:
                return CloneResult(
                    success=False, voice_id="", name=name,
                    error="plan_insufficient",
                )

            response.raise_for_status()
            data = response.json()
            voice_id = data.get("voice_id", "")

            logger.info("voice_cloned", name=name, voice_id=voice_id)
            return CloneResult(success=True, voice_id=voice_id, name=name)

        except httpx.HTTPStatusError as exc:
            logger.warning(
                "voice_clone_api_error",
                status=exc.response.status_code,
                detail=exc.response.text,
            )
            return CloneResult(
                success=False, voice_id="", name=name,
                error=f"api_error: {exc.response.status_code}",
            )
        except Exception as exc:
            logger.warning("voice_clone_failed", error=str(exc))
            return CloneResult(
                success=False, voice_id="", name=name,
                error=f"api_error: {exc}",
            )

    async def clone_from_tier(
        self,
        tier: CosmicTier,
        sample_paths: list[str | Path],
    ) -> CloneResult:
        """Clone a voice using metadata from VOICE_MESH for the given tier.

        Parameters
        ----------
        tier:
            The CosmicTier to clone a voice for.
        sample_paths:
            Paths to audio sample files.

        Returns
        -------
        CloneResult:
            Success with new voice_id, or failure with error.
        """
        config = VOICE_MESH.get(tier)
        if config is None:
            return CloneResult(
                success=False, voice_id="", name=tier.name,
                error=f"no_mesh_entry: {tier.name}",
            )

        name = f"{config.voice_name}_clone_{tier.name}"
        description = f"Cloned voice for {tier.persona} ({config.tone_register})"
        return await self.clone_voice(name, description, sample_paths)

    def update_mesh(self, tier: CosmicTier, cloned_voice_id: str) -> VoiceConfig:
        """Return a new VoiceConfig with the cloned voice_id.

        Does NOT mutate VOICE_MESH — returns a new frozen dataclass.

        Parameters
        ----------
        tier:
            The tier to update.
        cloned_voice_id:
            The new voice ID from cloning.

        Returns
        -------
        VoiceConfig:
            New config with updated voice_id. Other fields preserved.
        """
        existing = VOICE_MESH.get(tier)
        if existing is None:
            return VoiceConfig(
                voice_id=cloned_voice_id,
                voice_name=f"Cloned_{tier.name}",
                tier=tier,
                stability=0.5,
                similarity_boost=0.5,
                tone_register="cloned",
            )

        return VoiceConfig(
            voice_id=cloned_voice_id,
            voice_name=existing.voice_name,
            tier=existing.tier,
            stability=existing.stability,
            similarity_boost=existing.similarity_boost,
            tone_register=existing.tone_register,
        )


__all__ = [
    "CloneResult",
    "VoiceCloner",
]
