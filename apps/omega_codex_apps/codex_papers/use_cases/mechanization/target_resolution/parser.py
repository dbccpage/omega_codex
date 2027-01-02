"""Lakefile text parser. Disk reads go through LeanWorkspacePort."""

from __future__ import annotations

import re
from pathlib import Path

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop import Err, Ok, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_papers.domain.mechanization.target_resolution_models import (
    EXTERNAL_ROOTS,
    LakeLibSpec,
    LeanWorkspacePort,
)
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.io_result import io_result

_LEAN_LIB = re.compile(
    r"lean_lib\s+[«\"]?([A-Za-z0-9_]+)[»\"]?\s*(?:where)?(.*?)(?=\nlean_lib|\Z)",
    re.S,
)
_SRC_DIR = re.compile(r'srcDir\s*:=\s*"([^"]+)"')
_ROOTS_BLOCK = re.compile(r"roots\s*:=\s*#\[(.*?)\]", re.S)
_ROOT_NAME = re.compile(r"`[«\"]?([A-Za-z0-9_.]+)")
_DECLARED = re.compile(r"^lean_lib\s", re.M)


class LakefileParser:
    """Extracts declared lean_lib specifications from a Lake configuration."""

    def __init__(self, source: LeanWorkspacePort) -> None:
        self._source = source

    def parse_text(self, text: str) -> tuple[LakeLibSpec, ...]:
        """Parse raw lakefile contents into structured LakeLibSpec objects."""
        libs: list[LakeLibSpec] = []
        for match in _LEAN_LIB.finditer(text):
            name, body = match.group(1), match.group(2)
            src_dir = _SRC_DIR.search(body)
            block = _ROOTS_BLOCK.search(body)
            raw_roots = _ROOT_NAME.findall(block.group(1)) if block else []
            filtered = tuple(
                root
                for root in (raw_roots or [name])
                if root.split(".")[0] not in EXTERNAL_ROOTS
            )
            libs.append(
                LakeLibSpec(
                    name=name,
                    src_dir=src_dir.group(1) if src_dir else "",
                    roots=filtered,
                )
            )
        return tuple(libs)

    def parse(self, lakefile_path: Path) -> Result[tuple[LakeLibSpec, ...], Refusal]:
        """Parse a lakefile. A missing file is an empty success. A partial parse is a refusal."""
        present = io_result(lakefile_path, lambda: self._source.is_file(lakefile_path))
        if present.is_err:
            return present
        if not present.unwrap():
            return Ok(())
        loaded = io_result(lakefile_path, lambda: self._source.read_text(lakefile_path))
        if loaded.is_err:
            return loaded
        text = loaded.unwrap()
        libs = self.parse_text(text)
        if not libs:
            return Err(
                Refusal(
                    code="lean.parse.empty",
                    message=(
                        "error: parsed 0 lean_lib from the lakefile -- "
                        "refusing to report a clean bill of health."
                    ),
                    locus=str(lakefile_path),
                )
            )
        declared = len(_DECLARED.findall(text))
        if declared != len(libs):
            return Err(
                Refusal(
                    code="lean.parse.partial",
                    message=(
                        f"error: lakefile declares {declared} lean_lib but the parser "
                        f"recovered {len(libs)}. A partial parse would read as an "
                        "improvement. Refusing to report."
                    ),
                    locus=str(lakefile_path),
                )
            )
        return Ok(libs)
