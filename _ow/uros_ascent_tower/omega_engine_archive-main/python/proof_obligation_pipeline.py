"""Filesystem pipeline for typed proof-obligation handoff artifacts."""

from __future__ import annotations

from pathlib import Path
from typing import Any

from omega_research_engine.proof_obligation_bridge import compile_proof_obligation
from omega_symbol_game.research_packets import canonical_bytes


def compile_proof_obligation_artifact(
    *, output_path: str | Path, **coordinates: Any
) -> dict[str, Any]:
    """Compile a pure handoff in the engine, then persist it at the pipeline edge."""
    result = compile_proof_obligation(**coordinates)
    path = Path(output_path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result) + b"\n")
    return result


__all__ = ["compile_proof_obligation_artifact"]
