"""Build a paper package in a separate directory and hash what was built.

The source package is only read, so its manuscript, manifests and receipts keep
their bytes. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
from pathlib import Path
from typing import Any

from ...domain.rules.ports import PaperRulesUnavailableError
from .rebuild import PipelineStepName, StepStatus, find_root_manuscript, rebuild_package

BUILT_SUFFIXES = (".md", ".tex", ".pdf", ".txt", ".zip")
MANIFESTS = ("SHA256SUMS", "MANIFEST.sha256")
NOT_COPIED = shutil.ignore_patterns("__pycache__", ".lake", ".git")


def _root_files(root: Path) -> list[Path]:
    return [
        path for path in sorted(root.iterdir())
        if path.is_file() and (path.suffix in BUILT_SUFFIXES or path.name in MANIFESTS)
    ]


def _digests(root: Path) -> dict[str, str]:
    return {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in _root_files(root)}


def _stamps(root: Path) -> dict[str, tuple[int, int, int]]:
    """Identify each file's last write, which a rebuild to the same bytes still changes."""
    stats = {path.name: path.stat() for path in _root_files(root)}
    return {name: (stat.st_mtime_ns, stat.st_ino, stat.st_size) for name, stat in stats.items()}


def _release_zips(source: Path) -> list[str]:
    """Generated release ZIPs carry the source directory's name, which the copy does not have."""
    name = re.compile(rf"{re.escape(source.name)}_\d{{4}}-\d{{2}}-\d{{2}}\.zip")
    return sorted(path.name for path in source.iterdir() if name.fullmatch(path.name))


def _is_link_loop(path: Path) -> bool:
    """Ask the file system, because Path.resolve() returns a looping link unchanged from Python 3.13 on."""
    try:
        path.stat()
    except FileNotFoundError:  # a dangling link; its target still decides
        return False
    except OSError:
        return True
    return False


def _escaping_links(root: Path) -> list[str]:
    """Links in the copy that lead out of it, back into the source or anywhere else."""
    found = []
    for directory, folders, files in os.walk(root):
        for path in (Path(directory) / name for name in (*folders, *files)):
            if not path.is_symlink():
                continue
            inside = not _is_link_loop(path) and path.resolve().is_relative_to(root)
            if not inside:
                found.append(path.relative_to(root).as_posix())
    return sorted(found)


def _stage(source: Path, target: Path, skipped: list[str]) -> None:
    def ignore(directory: str, names: list[str]) -> set[str]:
        ignored = set(NOT_COPIED(directory, names))
        return ignored | set(skipped) if Path(directory) == source else ignored

    shutil.copytree(source, target, symlinks=True, ignore=ignore)
    links = _escaping_links(target)
    if links:
        shutil.rmtree(target)
        raise ValueError(f"Links must stay inside the paper package; replace these with files: {', '.join(links)}")


def _checked_pdf(target: Path, steps: list[dict[str, str]]) -> set[str]:
    """The PDF counts as built when the TeX pass reproduced its bytes and left the file in place."""
    passed = {StepStatus.PASS.value, StepStatus.UPDATED.value}
    if not any(step["step"] == PipelineStepName.PDF_REBUILD.value and step["status"] in passed for step in steps):
        return set()
    manuscript, _ = find_root_manuscript(target)
    return {manuscript.with_suffix(".pdf").name} if manuscript else set()


def build_copy(paper_dir: Path, build_dir: Path, verbose: bool = False) -> dict[str, Any]:
    """Copy the package, rebuild the copy, and report each root file the build wrote."""
    source, target = paper_dir.resolve(), build_dir.resolve()
    if not source.is_dir():
        raise ValueError(f"Paper directory not found: {source}")
    if target.exists():
        raise ValueError(f"Choose a new build directory: {target}")
    if target.is_relative_to(source):
        raise ValueError("The build directory must be outside the paper package")
    skipped = _release_zips(source)
    _stage(source, target, skipped)
    original, staged = _digests(source), _stamps(target)
    try:
        result = rebuild_package(target, verbose=verbose)
    except (OSError, ValueError, PaperRulesUnavailableError) as error:
        result = {"success": False, "steps": [], "errors": [f"{type(error).__name__}: {error}"]}
    written = {name for name, stamp in _stamps(target).items() if staged.get(name) != stamp}
    written |= _checked_pdf(target, result["steps"])
    built = {name: digest for name, digest in _digests(target).items() if name in written}
    return {
        "schema": "codex_papers.build_copy.v1",
        "authority_effect": "None",
        "source": str(source),
        "build_dir": str(target),
        "success": bool(result["success"]),
        "steps": result["steps"],
        "errors": result["errors"],
        "release_zips_left_out": skipped,
        "sha256_of_built_root_files": built,
        "built_files_identical_to_source": sorted(name for name, digest in built.items() if original.get(name) == digest),
    }
