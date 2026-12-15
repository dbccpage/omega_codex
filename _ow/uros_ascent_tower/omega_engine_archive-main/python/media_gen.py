"""
--- yaml
title: media_gen
file_name: media_gen.py
file_location: ~/anomalon/anomalon_kernel/application/services/publisher/media_gen.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Media generation: Eleven Labs .mp3 voiceover and Manim .mp4 video.

Voice: ELEVEN_LABS_API_KEY or ELEVENLABS_API_KEY in env (httpx to REST API).
Video: Manim (optional dependency); uses claim symmetry metrics (entropy, coherence).
"""

import os
import tempfile
from pathlib import Path

import httpx
import structlog

logger = structlog.get_logger()

# Env keys for Eleven Labs (plan: ELEVEN_LABS_API_KEY or ELEVENLABS_API_KEY)
ELEVENLABS_KEY_ENV = "ELEVENLABS_API_KEY"
ELEVEN_LABS_KEY_ENV = "ELEVEN_LABS_API_KEY"
DEFAULT_VOICE_ID = "21m00Tcm4TlvDq8ikWAM"  # Rachel
ELEVENLABS_API_BASE = "https://api.elevenlabs.io/v1"


def _elevenlabs_api_key() -> str:
    return (os.getenv(ELEVENLABS_KEY_ENV) or os.getenv(ELEVEN_LABS_KEY_ENV) or "").strip()


async def generate_audio(
    text: str,
    voice_id: str | None = None,
    output_path: str | Path | None = None,
    stability: float | None = None,
    similarity_boost: float | None = None,
) -> str | None:
    """Generate .mp3 voiceover via Eleven Labs REST API.

    Args:
        text: Script to synthesize.
        voice_id: Optional voice ID (defaults to Rachel if not set).
        output_path: Optional path to write .mp3; otherwise a temp file is used.
        stability: Optional ElevenLabs stability (0.0–1.0). Sent as voice_settings when provided.
        similarity_boost: Optional ElevenLabs similarity_boost (0.0–1.0). Sent as voice_settings when provided.

    Returns:
        Path to the .mp3 file, or None if API key missing or request fails.
    """
    api_key = _elevenlabs_api_key()
    if not api_key:
        logger.warning("Eleven Labs API key not set; set %s or %s", ELEVEN_LABS_KEY_ENV, ELEVENLABS_KEY_ENV)
        return None

    vid = voice_id or DEFAULT_VOICE_ID
    url = f"{ELEVENLABS_API_BASE}/text-to-speech/{vid}?output_format=mp3_44100_128"
    payload: dict[str, object] = {"text": text, "model_id": "eleven_multilingual_v2"}

    if stability is not None or similarity_boost is not None:
        voice_settings: dict[str, float] = {}
        if stability is not None:
            voice_settings["stability"] = stability
        if similarity_boost is not None:
            voice_settings["similarity_boost"] = similarity_boost
        payload["voice_settings"] = voice_settings

    if output_path:
        out = output_path
    else:
        # Use NamedTemporaryFile for secure temp file creation
        fd, out = tempfile.mkstemp(suffix=".mp3")
        os.close(fd)  # Close the file descriptor; we'll write via httpx
    path = Path(out)
    path.parent.mkdir(parents=True, exist_ok=True)

    try:
        async with httpx.AsyncClient(timeout=60.0) as client:
            response = await client.post(
                url,
                json=payload,
                headers={"xi-api-key": api_key, "Content-Type": "application/json"},
            )
        response.raise_for_status()
        path.write_bytes(response.content)
        return str(path.resolve())
    except httpx.HTTPStatusError as e:
        logger.warning("Eleven Labs API error: %s %s", e.response.status_code, e.response.text)
        if path.exists():
            path.unlink(missing_ok=True)
        return None
    except Exception as e:
        logger.exception("Eleven Labs generate_audio failed: %s", e)
        if path.exists():
            path.unlink(missing_ok=True)
        return None


def generate_video(
    entropy: float = 0.5,
    coherence: float = 0.5,
    claim_text: str | None = None,
    output_path: str | Path | None = None,
) -> str | None:
    """Generate .mp4 via Manim from claim symmetry metrics.

    Minimal scene for CI; CPU/RAM heavy — avoid running with many browser tabs open.
    Requires optional dependency: pip install manim (or anomalon[publisher]).

    Args:
        entropy: Claim symmetry metric (0..1).
        coherence: Claim symmetry metric (0..1).
        claim_text: Optional text to display in scene.
        output_path: Optional path for .mp4; otherwise temp file.

    Returns:
        Path to the .mp4 file, or None if Manim not available or render fails.
    """
    try:
        from manim import Scene, Text
        from manim.config import config
    except ImportError:
        logger.warning("manim not installed; pip install manim")
        return None

    if output_path:
        out = output_path
    else:
        # Use NamedTemporaryFile for secure temp file creation
        fd, out = tempfile.mkstemp(suffix=".mp4")
        os.close(fd)  # Close the file descriptor; manim will write the file
    path = Path(out)
    path.parent.mkdir(parents=True, exist_ok=True)

    class _MetricScene(Scene):
        def construct(self) -> None:
            t = Text(
                f"Entropy: {entropy:.2f}  Coherence: {coherence:.2f}",
                font_size=36,
            )
            self.add(t)
            if claim_text:
                sub = Text(claim_text[:80] + ("..." if len(claim_text) > 80 else ""), font_size=24)
                sub.next_to(t, direction=2)
                self.add(sub)

    try:
        config.output_file = str(path)
        config.quality = "l"
        _MetricScene().render()
        return str(path.resolve())
    except Exception as e:
        logger.exception("Manim generate_video failed: %s", e)
        if path.exists():
            path.unlink(missing_ok=True)
        return None
