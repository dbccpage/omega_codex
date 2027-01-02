"""Resolves module root paths and identifies cross-srcDir collisions."""

from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path
from types import MappingProxyType

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop import Err, Ok, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_papers.domain.mechanization.target_resolution_models import (
    LakeLibSpec,
    LeanWorkspacePort,
)
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.io_result import io_result
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.parser import (
    LakefileParser,
)

_CANDIDATE_PARTS = (
    ("lean4", "genx"),
    ("lean4",),
    ("omega_engine", "lean4"),
)


class TargetResolver:
    """Evaluates whether declared Lean roots exist and detects name collisions."""

    def __init__(
        self,
        source: LeanWorkspacePort,
        parser: LakefileParser | None = None,
    ) -> None:
        self._source = source
        self.parser = parser if parser is not None else LakefileParser(source)

    def _is_file(self, path: Path) -> Result[bool, Refusal]:
        return io_result(path, lambda: self._source.is_file(path))

    def _is_dir(self, path: Path) -> Result[bool, Refusal]:
        return io_result(path, lambda: self._source.is_dir(path))

    def locate_lean4_dir(self, root_dir: Path) -> Result[Path, Refusal]:
        """Resolve the lean4 directory location containing lakefile.lean."""
        candidates = tuple(root_dir.joinpath(*parts) for parts in _CANDIDATE_PARTS)
        for cand in candidates:
            found = self._is_file(cand / "lakefile.lean")
            if found.is_err:
                return found
            if found.unwrap():
                return Ok(cand)
        for cand in candidates:
            directory = self._is_dir(cand)
            if directory.is_err:
                return directory
            if directory.unwrap():
                return Ok(cand)
        return Ok(root_dir / "lean4")

    def unresolvable(
        self, root_dir: Path, lib: LakeLibSpec
    ) -> Result[tuple[str, ...], Refusal]:
        """Roots that resolve to no file on disk."""
        located = self.locate_lean4_dir(root_dir)
        if located.is_err:
            return located
        base = located.unwrap()
        if lib.src_dir:
            base = base / lib.src_dir
        missing: list[str] = []
        for root_name in lib.roots:
            path = base / f"{root_name.replace('.', '/')}.lean"
            present = self._is_file(path)
            if present.is_err:
                return present
            if not present.unwrap():
                missing.append(root_name)
        return Ok(tuple(sorted(missing)))

    def _parsed_libs(
        self, root_dir: Path
    ) -> Result[tuple[LakeLibSpec, ...] | None, Refusal]:
        located = self.locate_lean4_dir(root_dir)
        if located.is_err:
            return located
        lakefile = located.unwrap() / "lakefile.lean"
        present = self._is_file(lakefile)
        if present.is_err:
            return present
        if not present.unwrap():
            return Ok(None)
        return self.parser.parse(lakefile)

    def declared_roots(
        self, root_dir: Path
    ) -> Result[Mapping[str, tuple[str, ...]], Refusal]:
        """Map root module name to the 'lib:srcDir' entries declaring it."""
        parsed = self._parsed_libs(root_dir)
        if parsed.is_err:
            return parsed
        libs = parsed.unwrap()
        if libs is None:
            return Ok(MappingProxyType({}))
        located = self.locate_lean4_dir(root_dir)
        if isinstance(located, Err):
            return located
        lean_dir = located.unwrap()
        out: dict[str, list[str]] = {}
        for lib in libs:
            base = lean_dir / lib.src_dir if lib.src_dir else lean_dir
            for root_name in lib.roots:
                path = base / f"{root_name.replace('.', '/')}.lean"
                present = self._is_file(path)
                if present.is_err:
                    return present
                if present.unwrap():
                    out.setdefault(root_name, []).append(f"{lib.name}:{lib.src_dir}")
        frozen = {name: tuple(entries) for name, entries in out.items()}
        return Ok(MappingProxyType(frozen))

    def collisions(
        self, root_dir: Path
    ) -> Result[Mapping[str, tuple[str, ...]], Refusal]:
        """Root module names claimed by two or more libs from different srcDirs."""
        declared = self.declared_roots(root_dir)
        if declared.is_err:
            return declared
        out: dict[str, tuple[str, ...]] = {}
        for name, libs in declared.unwrap().items():
            dirs = {entry.split(":", 1)[1] for entry in libs}
            if len(dirs) > 1:
                out[name] = tuple(sorted(libs))
        return Ok(MappingProxyType(out))

    def measure(self, root_dir: Path) -> Result[Mapping[str, int], Refusal]:
        """Target name to the count of roots that resolve to nothing."""
        parsed = self._parsed_libs(root_dir)
        if parsed.is_err:
            return parsed
        libs = parsed.unwrap()
        if libs is None:
            return Ok(MappingProxyType({}))
        counts: dict[str, int] = {}
        for lib in libs:
            missing = self.unresolvable(root_dir, lib)
            if missing.is_err:
                return missing
            missed = missing.unwrap()
            if missed:
                counts[lib.name] = len(missed)
        return Ok(MappingProxyType(counts))
