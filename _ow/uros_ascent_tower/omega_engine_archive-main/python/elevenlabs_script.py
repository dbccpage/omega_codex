"""
--- yaml
title: elevenlabs_script
file_name: elevenlabs_script.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 5
logic_system: Functor (Lift)
substrate: Python
---

ELEVENLABS SCRIPT EXPORTER: DIALOGUE → JSON
=============================================

Lifts DialogueScene to ElevenLabs-ready JSON scripts.
Pure data transformation — no API calls, no keys required.

Sprint 157 / SAGA-005 — Story Engine foundation.
"""

from __future__ import annotations

import json
from pathlib import Path

from anomalon_kernel.frontend.ui.dialogue_generator import DialogueScene
from anomalon_kernel.frontend.ui.voice_mesh import VOICE_MESH, VoiceConfig


class ElevenLabsScriptExporter:
    """Lifts DialogueScene objects into ElevenLabs batch synthesis JSON.

    Each DialogueLine becomes a synthesis request entry with:
    - text: the dialogue text
    - voice_id: from VOICE_MESH for the speaker's tier
    - voice_settings: stability and similarity_boost from VoiceConfig
    - model_id: ElevenLabs model for synthesis
    - metadata: speaker name, tier, stage direction

    This is a pure functor — no side effects, no API calls.
    """

    MODEL_ID = "eleven_multilingual_v2"

    def export_scene(self, scene: DialogueScene) -> dict:
        """Export a single DialogueScene as a JSON-serializable dict.

        Returns a dict with scene metadata and a list of synthesis entries.
        """
        entries: list[dict] = []

        for line in scene.lines:
            voice: VoiceConfig | None = VOICE_MESH.get(line.tier)
            voice_id = voice.voice_id if voice else ""
            stability = voice.stability if voice else 0.5
            similarity = voice.similarity_boost if voice else 0.5

            entries.append({
                "text": line.text,
                "voice_id": voice_id,
                "model_id": self.MODEL_ID,
                "voice_settings": {
                    "stability": stability,
                    "similarity_boost": similarity,
                },
                "metadata": {
                    "speaker": line.speaker,
                    "tier": line.tier.name,
                    "stage_direction": line.stage_direction,
                },
            })

        return {
            "scene_title": scene.title,
            "kernel_event": scene.kernel_event,
            "timestamp": scene.timestamp,
            "entries": entries,
        }

    def export_all(self, scenes: list[DialogueScene]) -> list[dict]:
        """Export multiple scenes as a list of JSON-serializable dicts."""
        return [self.export_scene(scene) for scene in scenes]

    def write_json(self, scenes: list[DialogueScene], path: Path) -> Path:
        """Export scenes to a JSON file.

        Creates parent directories if needed. Returns the resolved path.
        """
        path = Path(path)
        path.parent.mkdir(parents=True, exist_ok=True)
        data = self.export_all(scenes)
        path.write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")
        return path.resolve()


__all__ = [
    "ElevenLabsScriptExporter",
]
