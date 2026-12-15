"""Trace artifact / config types — twin of ``omega_trace::trace_types``.

AuthorityEffect: None. Diagnostic path helpers only.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Union

PathLike = Union[str, Path]


class TraceConfigError(ValueError):
    """``target_base_dir`` cannot be empty."""


class TraceArtifactIdError(ValueError):
    """Invalid TraceArtifactId field."""


class TracePathsError(ValueError):
    """Invalid TracePaths pairing."""


@dataclass(frozen=True)
class TraceConfig:
    trace_enabled: bool
    narrative_enabled: bool
    target_base_dir: Path

    @classmethod
    def new(
        cls,
        trace_enabled: bool,
        narrative_enabled: bool,
        target_base_dir: PathLike,
    ) -> "TraceConfig":
        # Match Rust: empty OsStr refused before path normalization.
        if isinstance(target_base_dir, str) and target_base_dir == "":
            raise TraceConfigError("target_base_dir cannot be empty")
        if isinstance(target_base_dir, Path) and not target_base_dir.parts:
            raise TraceConfigError("target_base_dir cannot be empty")
        base = Path(target_base_dir)
        return cls(
            trace_enabled=bool(trace_enabled),
            narrative_enabled=bool(narrative_enabled),
            target_base_dir=base,
        )


@dataclass(frozen=True)
class TraceArtifactId:
    test_name: str
    timestamp_compact: str
    run_id_short: str
    verdict: str

    @classmethod
    def new(
        cls,
        test_name: str,
        timestamp_compact: str,
        run_id_short: str,
        verdict: str,
    ) -> "TraceArtifactId":
        if not test_name:
            raise TraceArtifactIdError("test_name must be non-empty")
        if "_" not in timestamp_compact:
            raise TraceArtifactIdError("timestamp must contain underscore separator")
        if not run_id_short:
            raise TraceArtifactIdError("run id must be non-empty")
        if verdict not in ("satisfied", "failed"):
            raise TraceArtifactIdError("verdict must be satisfied or failed")
        return cls(test_name, timestamp_compact, run_id_short, verdict)

    def filename_base(self) -> str:
        return (
            f"uns_{self.test_name}__{self.verdict}__"
            f"{self.timestamp_compact}__{self.run_id_short}"
        )


@dataclass(frozen=True)
class TracePaths:
    trace_path: Path
    narrative_path: Path

    @classmethod
    def new(cls, trace_path: PathLike, narrative_path: PathLike) -> "TracePaths":
        t = Path(trace_path)
        n = Path(narrative_path)
        if t.suffix != ".json":
            raise TracePathsError("trace path must have .json extension")
        if n.suffix != ".md":
            raise TracePathsError("narrative path must have .md extension")
        return cls(trace_path=t, narrative_path=n)
