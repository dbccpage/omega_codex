"""
--- yaml
title: heartbeat
file_name: heartbeat.py
file_location: ~/anomalon/anomalon_kernel/application/services/sentinel_service/heartbeat.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Sentinel Engine -- Heartbeat verification via compression ratio.

Sprint 125: Provides a real computational task to verify the pipeline
is executing actual code, not simulating. Uses zlib compression ratio
as a deterministic measure of information density.

The compression ratio is a proxy for Kolmogorov complexity:
- Random noise: ratio ~1.0 (incompressible)
- Structured text: ratio 0.2-0.5 (compressible)
- Repeated patterns: ratio <0.1 (highly compressible)
- Empty/trivial: ratio 0.0 (degenerate)

This gives agents a physical, measurable heartbeat.
"""

from __future__ import annotations

import zlib

from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput


class SentinelEngine(Engine):
    """Heartbeat engine that computes compression ratios.

    Provides a real computational task to verify the nervous system
    is alive. No simulation, no fallback -- zlib either compresses
    or it doesn't.
    """

    name = "sentinel"

    async def process(self, input: EngineInput) -> EngineOutput:
        """Process input and return compression ratio.

        Args:
            input: EngineInput where content is a string to analyze.

        Returns:
            EngineOutput with compression ratio and metadata.
        """
        text = str(input.content)
        ratio = self.calculate_compression_ratio(text)

        return EngineOutput(
            request_id=input.request_id,
            result={
                "compression_ratio": ratio,
                "input_bytes": len(text.encode("utf-8")),
                "compressed_bytes": len(zlib.compress(text.encode("utf-8"))),
                "verdict": self._classify(ratio),
            },
            epistemic_score=None,
            metadata={"engine": self.name, "method": "zlib"},
            success=True,
        )

    @staticmethod
    def calculate_compression_ratio(text: str) -> float:
        """Calculate the compression ratio of text using zlib.

        Args:
            text: Input text to compress.

        Returns:
            Ratio of compressed size to original size (0.0 to 1.0+).
            Returns 0.0 for empty input.
        """
        if not text:
            return 0.0

        original = text.encode("utf-8")
        compressed = zlib.compress(original)

        return len(compressed) / len(original)

    @staticmethod
    def _classify(ratio: float) -> str:
        """Classify the compression ratio into a human-readable verdict."""
        if ratio == 0.0:
            return "DEGENERATE"
        if ratio < 0.1:
            return "HIGHLY_REPETITIVE"
        if ratio < 0.4:
            return "STRUCTURED"
        if ratio < 0.8:
            return "INFORMATION_DENSE"
        return "NEAR_RANDOM"
