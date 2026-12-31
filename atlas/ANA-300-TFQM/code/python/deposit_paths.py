"""Fail-closed paths shared by deposit verification, manifests and ZIP assembly."""

from __future__ import annotations

import hashlib
import os
import re
import stat
from pathlib import Path, PurePosixPath

MAX_RELATIVE_PATH_LENGTH = 250

PACKAGE_ROOT = Path(__file__).resolve().parent.parent
CODE_DIR = PACKAGE_ROOT / "code"
PYTHON_CONTROLS_DIR = CODE_DIR / "python"
RUST_DIR = CODE_DIR / "rust"
FINITE_QM_CRATE_DIR = RUST_DIR / "finite_qm"
TESTS_DIR = CODE_DIR / "tests"
LEAN_DIR = PACKAGE_ROOT / "lean4"
DOCS_DIR = PACKAGE_ROOT / "docs"
SOURCES_DIR = DOCS_DIR / "sources"
SCRIPTS_DIR = PACKAGE_ROOT / "scripts"
TOOLS_DIR = PACKAGE_ROOT / "tools"

EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".ipynb_checkpoints",
    ".lake",
    "dist",
    "build",
    "htmlcov",
    "dev_rips",
    "rt",
    "target",
    "b",
    "scratch",
    "_support",
    "evidence",
    "reconstruction_v1",
}
EXCLUDED_NAMES = {
    "SHA256SUMS",
    ".coverage",
    ".env",
    "DEPOSIT_CHECKLIST.md",
    ".gitkeep",
}
EXCLUDED_SUFFIXES = {
    ".zip",
    ".pyc",
    ".pyo",
    ".tmp",
    ".log",
    ".exe",
    ".pdb",
}

PYTHON_EXACT_MODULES = (
    "code/python/exact_carriers.py",
    "code/python/everettian_deutsch_wallace_control.py",
    "code/python/double_slit_complementarity_control.py",
    "code/python/wdp_generator_crosswalk_control.py",
)

STANDALONE_PYTHON_CONTROLS = (
    "code/python/double_slit_complementarity_control.py",
    "code/python/electroweak_dfm_weinberg_control.py",
    "code/python/everettian_deutsch_wallace_control.py",
    "code/python/finite_qm_expressibility_and_measurement_control.py",
    "code/python/four_wall_reconstruction_and_operad_control.py",
    "code/python/nonabelian_dfm_control.py",
    "code/python/observer_qm_witness.py",
    "code/python/pauli_spin_statistics_graph_control.py",
    "code/python/symanzik_two_forest_bphz_control.py",
    "code/python/wdp_generator_crosswalk_control.py",
)

STANDALONE_RUST_CONTROLS = (
    "code/rust/review_controls.rs",
    "code/rust/sign_controls.rs",
)


def _link(path: Path) -> bool:
    return path.is_symlink() or bool(getattr(path, "is_junction", lambda: False)())


def safe_path(root: Path, relative: str) -> Path:
    pure = PurePosixPath(relative)
    reserved = {
        "CON",
        "PRN",
        "AUX",
        "NUL",
        *(f"COM{i}" for i in range(1, 10)),
        *(f"LPT{i}" for i in range(1, 10)),
    }
    if (
        not relative
        or len(relative) > MAX_RELATIVE_PATH_LENGTH
        or not pure.parts
        or pure.is_absolute()
        or pure.as_posix() != relative
        or ".." in pure.parts
        or "\\" in relative
        or ":" in relative
        or any(ord(c) < 32 for c in relative)
        or any(p.rstrip(" .") != p or p.split(".")[0].upper() in reserved for p in pure.parts)
    ):
        raise ValueError(f"unsafe deposit path: {relative!r}")
    root = root.absolute()
    for ancestor in (root, *root.parents):
        if _link(ancestor):
            raise ValueError(f"symlink or junction in deposit root: {ancestor}")
    path = root
    for part in pure.parts:
        path = path / part
        if _link(path):
            raise ValueError(f"symlink or junction in deposit path: {relative}")
    if not path.resolve().is_relative_to(root.resolve()):
        raise ValueError(f"deposit path escapes root: {relative}")
    return path


def walk_files(
    root: Path,
    excluded_dirs: set[str],
    excluded_names: set[str],
    excluded_suffixes: set[str],
) -> list[Path]:
    safe_path(root, "__root_check__")
    files: list[Path] = []
    seen: set[str] = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        parent = Path(directory)
        for name in (*dirs, *names):
            if _link(parent / name):
                raise ValueError(f"symlink or junction in deposit: {parent / name}")
        dirs[:] = [
            name
            for name in dirs
            if name not in excluded_dirs
            and not name.startswith(".")
            and not name.endswith(".egg-info")
        ]
        for name in names:
            path = parent / name
            if name in excluded_names or path.suffix in excluded_suffixes:
                continue
            relative = path.relative_to(root).as_posix()
            safe_path(root, relative)
            if not stat.S_ISREG(path.stat().st_mode):
                raise ValueError(f"nonregular deposit file: {relative}")
            key = relative.casefold()
            if key in seen:
                raise ValueError(f"case-colliding deposit path: {relative}")
            seen.add(key)
            files.append(path)
    return sorted(files, key=lambda p: p.relative_to(root).as_posix())


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_manifest(root: Path, manifest: Path) -> list[tuple[str, str]]:
    safe_path(root, manifest.absolute().relative_to(root.absolute()).as_posix())
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for number, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        match = re.fullmatch(r"([a-fA-F0-9]{64})  (.+)", line)
        if match is None:
            raise ValueError(f"malformed manifest line {number}")
        digest, relative = match.groups()
        safe_path(root, relative)
        if relative.casefold() in seen:
            raise ValueError(f"duplicate or case-colliding manifest path: {relative}")
        if relative == manifest.name or relative.lower().endswith(".zip"):
            raise ValueError(f"circular manifest entry: {relative}")
        seen.add(relative.casefold())
        entries.append((relative, digest.lower()))
    return entries
