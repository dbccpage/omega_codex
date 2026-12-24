"""
--- yaml
title: audio_player
file_name: audio_player.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 5
logic_system: Coproduct (Platform Dispatch)
substrate: Python
---

CLI AUDIO PLAYER: PLATFORM-AWARE PLAYBACK
============================================

Plays synthesized dialogue audio through the terminal using
platform-native commands. Falls back gracefully if no player
is available.

Sprint 158 / SAGA-005 — STORY-158-003.
"""

from __future__ import annotations

import asyncio
import shutil
import sys
from dataclasses import dataclass
from pathlib import Path

import structlog

from anomalon_kernel.frontend.ui.audio_synthesizer import AudioManifest

logger = structlog.get_logger(__name__)


@dataclass(frozen=True, slots=True)
class PlaybackResult:
    """Result of playing an audio manifest.

    Attributes
    ----------
    played:
        Whether any audio was actually played.
    lines_played:
        Number of lines successfully played.
    lines_total:
        Total number of synthesized lines in the manifest.
    reason:
        If not played, why (e.g., "no_player", "not_synthesized").
    """

    played: bool
    lines_played: int
    lines_total: int
    reason: str = ""


def _detect_player() -> list[str] | None:
    """Detect a platform-appropriate audio player command.

    Returns the command prefix as a list, or None if no player found.

    Platform detection:
    - Windows: ``start /wait`` (built-in, always available)
    - macOS: ``afplay`` (built-in)
    - Linux: ``mpv``, ``aplay``, ``paplay`` (checked in order)
    """
    if sys.platform == "win32":
        return ["cmd", "/c", "start", "/wait", ""]
    elif sys.platform == "darwin":
        if shutil.which("afplay"):
            return ["afplay"]
        return None
    else:
        # Linux: try common players
        for player in ("mpv", "aplay", "paplay"):
            if shutil.which(player):
                return [player]
        return None


class CliAudioPlayer:
    """Plays audio files from an AudioManifest via platform-native commands.

    Parameters
    ----------
    inter_line_pause_ms:
        Pause between lines in milliseconds. Default: 500.
    """

    __slots__ = ("_pause_s",)

    def __init__(self, inter_line_pause_ms: float = 500.0) -> None:
        self._pause_s = inter_line_pause_ms / 1000.0

    async def play_manifest(self, manifest: AudioManifest) -> PlaybackResult:
        """Play all synthesized lines from a manifest.

        Parameters
        ----------
        manifest:
            The AudioManifest to play.

        Returns
        -------
        PlaybackResult:
            Summary of what was played and any issues.
        """
        if not manifest.synthesized:
            return PlaybackResult(
                played=False, lines_played=0, lines_total=0,
                reason="not_synthesized",
            )

        player_cmd = _detect_player()
        if player_cmd is None:
            return PlaybackResult(
                played=False, lines_played=0,
                lines_total=len(manifest.entries),
                reason="no_player",
            )

        lines_played = 0
        synthesized_entries = [e for e in manifest.entries if e.synthesized and e.mp3_path]

        for entry in synthesized_entries:
            mp3 = Path(entry.mp3_path)  # type: ignore[arg-type]
            if not mp3.exists():
                logger.warning("audio_file_missing", path=str(mp3))
                continue

            try:
                cmd = [*player_cmd, str(mp3)]
                proc = await asyncio.create_subprocess_exec(
                    *cmd,
                    stdout=asyncio.subprocess.DEVNULL,
                    stderr=asyncio.subprocess.DEVNULL,
                )
                await proc.wait()
                lines_played += 1
            except Exception as exc:
                logger.warning("audio_playback_error", path=str(mp3), error=str(exc))

            if self._pause_s > 0:
                await asyncio.sleep(self._pause_s)

        return PlaybackResult(
            played=lines_played > 0,
            lines_played=lines_played,
            lines_total=len(synthesized_entries),
        )


__all__ = [
    "CliAudioPlayer",
    "PlaybackResult",
]
