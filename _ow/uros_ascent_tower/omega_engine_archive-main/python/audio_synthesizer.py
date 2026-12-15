"""
--- yaml
title: audio_synthesizer
file_name: audio_synthesizer.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 5
logic_system: Functor (Lift)
substrate: Python
---

AUDIO SYNTHESIZER: DIALOGUE SCENE → MP3 PIPELINE
===================================================

Takes a DialogueScene and produces MP3 per line via ElevenLabs TTS.
Maps each speaker's CosmicTier to voice_id + stability + similarity_boost
from the VOICE_MESH.

Sprint 158 / SAGA-005 — STORY-158-002.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

import structlog

from anomalon_kernel.frontend.ui.dialogue_generator import DialogueLine, DialogueScene
from anomalon_kernel.frontend.ui.voice_mesh import VOICE_MESH

logger = structlog.get_logger(__name__)


@dataclass(frozen=True, slots=True)
class AudioEntry:
    """Metadata for a single synthesized dialogue line.

    Attributes
    ----------
    speaker:
        Character name.
    text:
        The dialogue text that was synthesized.
    mp3_path:
        Path to the MP3 file, or None if synthesis failed or was skipped.
    synthesized:
        Whether synthesis was attempted and succeeded.
    error:
        Error message if synthesis failed.
    """

    speaker: str
    text: str
    mp3_path: str | None = None
    synthesized: bool = False
    error: str = ""


@dataclass(frozen=True, slots=True)
class AudioManifest:
    """Result of synthesizing a full DialogueScene.

    Attributes
    ----------
    scene_title:
        Title of the source scene.
    entries:
        Per-line synthesis results.
    synthesized:
        True if at least one entry was successfully synthesized.
    output_dir:
        Directory containing the MP3 files.
    """

    scene_title: str
    entries: tuple[AudioEntry, ...]
    synthesized: bool
    output_dir: str


class AudioSynthesizer:
    """Synthesizes a DialogueScene into MP3 files via ElevenLabs TTS.

    Calls ``generate_audio()`` per line with the correct voice_id,
    stability, and similarity_boost from VOICE_MESH.

    Lines with empty voice_id (ANOMALON tier) are skipped.
    Graceful on missing API key: all entries get ``synthesized=False``.
    Handles partial failures (some lines succeed, some fail).
    """

    async def synthesize_scene(
        self,
        scene: DialogueScene,
        output_dir: Path,
    ) -> AudioManifest:
        """Synthesize all lines in a scene to MP3 files.

        Parameters
        ----------
        scene:
            The DialogueScene to synthesize.
        output_dir:
            Directory to write MP3 files into.

        Returns
        -------
        AudioManifest:
            Manifest with per-line results and overall success flag.
        """
        from anomalon_kernel.application.services.publisher.media_gen import generate_audio

        output_dir = Path(output_dir)
        output_dir.mkdir(parents=True, exist_ok=True)

        entries: list[AudioEntry] = []
        any_synthesized = False

        for i, line in enumerate(scene.lines):
            entry = await self._synthesize_line(line, i, output_dir, generate_audio)
            entries.append(entry)
            if entry.synthesized:
                any_synthesized = True

        return AudioManifest(
            scene_title=scene.title,
            entries=tuple(entries),
            synthesized=any_synthesized,
            output_dir=str(output_dir),
        )

    async def _synthesize_line(
        self,
        line: DialogueLine,
        index: int,
        output_dir: Path,
        generate_audio: object,
    ) -> AudioEntry:
        """Synthesize a single dialogue line."""
        voice_config = VOICE_MESH.get(line.tier)
        voice_id = voice_config.voice_id if voice_config else ""

        # Skip lines with empty voice_id (ANOMALON tier)
        if not voice_id:
            return AudioEntry(
                speaker=line.speaker,
                text=line.text,
                synthesized=False,
                error="empty_voice_id",
            )

        stability = voice_config.stability if voice_config else None
        similarity_boost = voice_config.similarity_boost if voice_config else None
        mp3_path = output_dir / f"line_{index:03d}_{line.speaker.lower()}.mp3"

        try:
            result = await generate_audio(  # type: ignore[operator]
                text=line.text,
                voice_id=voice_id,
                output_path=mp3_path,
                stability=stability,
                similarity_boost=similarity_boost,
            )
            if result is not None:
                return AudioEntry(
                    speaker=line.speaker,
                    text=line.text,
                    mp3_path=result,
                    synthesized=True,
                )
            else:
                return AudioEntry(
                    speaker=line.speaker,
                    text=line.text,
                    synthesized=False,
                    error="api_key_missing_or_request_failed",
                )
        except Exception as exc:
            logger.warning(
                "audio_synthesize_line_failed",
                speaker=line.speaker,
                index=index,
                error=str(exc),
            )
            return AudioEntry(
                speaker=line.speaker,
                text=line.text,
                synthesized=False,
                error=str(exc),
            )


__all__ = [
    "AudioEntry",
    "AudioManifest",
    "AudioSynthesizer",
]
