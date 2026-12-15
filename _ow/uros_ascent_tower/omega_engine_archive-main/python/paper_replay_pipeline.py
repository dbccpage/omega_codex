"""Filesystem boundary for content-addressed paper replay modules."""

from __future__ import annotations

import hashlib
from pathlib import Path

from omega_research_engine.paper_obstruction_trace import PaperObstructionTrace
from omega_research_engine.paper_replay import PaperReplayError, render_replay_module
from omega_research_engine.paper_resolution import PaperRepairProposal


class ModuleEmissionCollision(RuntimeError):
    """Content-addressed module path already holds different bytes."""


def emit_paper_dda_module(
    *,
    modules_dir: str | Path,
    bundle_root: str | Path,
    run_id: str,
    step_index: int,
    proposal: PaperRepairProposal,
    trace: PaperObstructionTrace,
) -> tuple[Path, str]:
    modules_path = Path(modules_dir)
    bundle_path = Path(bundle_root)
    text = render_replay_module(run_id=run_id, proposal=proposal, trace=trace)
    encoded = text.encode("utf-8")
    module_hash = hashlib.sha256(encoded).hexdigest()
    out = modules_path / f"step_{step_index:02d}_{module_hash[:16]}.py"
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists() and out.read_bytes() != encoded:
        raise ModuleEmissionCollision(str(out))
    out.write_bytes(encoded)
    for banned in ("exec(", "eval(", "sys.path", "__import__("):
        if banned in text.lower():
            raise PaperReplayError(f"forbidden token in generated module: {banned}")
    try:
        rel_str = out.resolve().relative_to(bundle_path.resolve()).as_posix()
    except ValueError as error:
        raise PaperReplayError("module path escapes the bundle") from error
    if not rel_str.startswith("dda/modules/"):
        raise PaperReplayError(f"module must live under dda/modules/; got {rel_str!r}")
    return out, rel_str


__all__ = ["ModuleEmissionCollision", "emit_paper_dda_module"]
