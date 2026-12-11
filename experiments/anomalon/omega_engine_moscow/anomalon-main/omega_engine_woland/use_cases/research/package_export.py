"""AuthorityEffect: None. 
"""

from __future__ import annotations

import hashlib
import json
import uuid
import zipfile
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable, Optional

from omega_engine_woland.domain.research.paper_run_graph import PaperRunGraphError
from omega_engine_woland.domain.research.protocols import (
    PaperCarrierPort,
    get_paper_carrier_port,
)

# Align skip policy with snapshot.py (export must not ship secrets/cache).
# Charter: agent receipts off public face (RULE_SMALLEST_PUBLIC_OBJECT_CHARTER_001).
_SKIP_DIR_NAMES = frozenset(
    {
        ".git",
        ".venv",
        "venv",
        "__pycache__",
        "node_modules",
        "target",
        ".mypy_cache",
        ".pytest_cache",
        "exports",
        "dev_rips",
        "rt",
        "scratchpad",
        "paper_build_prep",
        "rips",
        "_support",
        "support",
    }
)
_SKIP_FILE_SUFFIXES = frozenset({".pyc", ".pyo", ".env", ".zip"})
_SKIP_FILE_NAMES = frozenset({".env", ".env.local"})

# Soft cap to avoid accidental multi-GB zips in demos (bytes).
_DEFAULT_MAX_TOTAL_BYTES = 50 * 1024 * 1024


class PackageExportError(ValueError):
    """ZIP export failure."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def _iter_files(root: Path) -> Iterable[Path]:
    root = root.resolve()
    if not root.is_dir():
        raise PackageExportError(f"not a directory: {root}")
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel_parts = p.relative_to(root).parts
        if any(part in _SKIP_DIR_NAMES for part in rel_parts[:-1]):
            continue
        if p.name in _SKIP_FILE_NAMES or p.name.startswith("omc_"):
            continue
        if p.suffix in _SKIP_FILE_SUFFIXES:
            continue
        yield p


@dataclass(frozen=True)
class ExportReceipt:
    export_id: str
    job_id: str
    package_id: str
    paper_stem: str
    paper_root: str
    zip_path: str
    tree_sha256: str
    zip_sha256: str
    file_count: int
    total_bytes: int
    created_at_utc: str
    authority_effect: str = "None"
    claims_global_green: bool = False
    schema_version: str = "omega.oears.package_export.v0"
    sprint: str = "sprint-ort-oears-v1-s6"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise PackageExportError("authority_effect must be None")
        if self.claims_global_green:
            raise PackageExportError("export must not claim GlobalGreen")

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "export_id": self.export_id,
            "job_id": self.job_id,
            "package_id": self.package_id,
            "paper_stem": self.paper_stem,
            "paper_root": self.paper_root,
            "zip_path": self.zip_path,
            "tree_sha256": self.tree_sha256,
            "zip_sha256": self.zip_sha256,
            "file_count": self.file_count,
            "total_bytes": self.total_bytes,
            "created_at_utc": self.created_at_utc,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "sprint": self.sprint,
            "note": "ZIP is a package snapshot export, not promotion or GlobalGreen.",
        }


def sync_lean4_mirror(paper_root: Path | str) -> bool:
    """Synchronize Lean4 research_programs files to paper's lean4/ mirror directory."""
    try:
        root = Path(paper_root).resolve()
        parts = root.parts
        if "published" in parts:
            idx = parts.index("published")
            sub_path = Path(*parts[idx + 1:])
            repo_root = Path(*parts[:idx]).parent
            lean_src = repo_root / "lean4" / "research_programs" / sub_path
            if lean_src.is_dir():
                dest_dir = root / "lean4"
                dest_dir.mkdir(parents=True, exist_ok=True)
                for f in lean_src.glob("*.lean"):
                    (dest_dir / f.name).write_bytes(f.read_bytes())
                manifest = lean_src / "manifest.json"
                if manifest.is_file():
                    (dest_dir / manifest.name).write_bytes(manifest.read_bytes())
                return True
    except Exception:
        pass
    return False


def export_package_zip(
    *,
    paper_root: Path | str,
    dest_zip: Path | str,
    package_id: str = "",
    paper_stem: str = "",
    job_id: str = "",
    max_total_bytes: int = _DEFAULT_MAX_TOTAL_BYTES,
    extra_manifest: Optional[dict[str, Any]] = None,
    carrier_port: PaperCarrierPort | None = None,
) -> ExportReceipt:
    """
    Write a ZIP of paper_root (content files only) plus oears_export_manifest.json.
    Synchronizes the Lean4 mirror before freezing the package snapshot.

    Estate search/index maintenance was retired from AnomalonPy and is not an
    implicit side effect of package export.
    """
    sync_lean4_mirror(paper_root)

    root = Path(paper_root).resolve()
    if not root.is_dir():
        raise PackageExportError(f"paper_root not a directory: {root}")

    files = list(_iter_files(root))
    total = sum(f.stat().st_size for f in files)
    if total > max_total_bytes:
        raise PackageExportError(
            f"package too large to export: {total} bytes > max {max_total_bytes}"
        )

    try:
        port = carrier_port or get_paper_carrier_port()
        tree_hash = port.compute_tree_hash(root)
    except PaperRunGraphError as e:
        raise PackageExportError(str(e)) from e

    dest = Path(dest_zip)
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists():
        dest.unlink()

    export_id = str(uuid.uuid4())
    pkg_id = package_id.strip() or job_id.strip() or root.name
    stem = paper_stem.strip() or root.name
    created = _utc_now()

    file_entries = []
    for f in files:
        rel = f.relative_to(root).as_posix()
        body = f.read_bytes()
        file_entries.append(
            {
                "path": rel,
                "bytes": len(body),
                "sha256": hashlib.sha256(body).hexdigest(),
            }
        )

    manifest: dict[str, Any] = {
        "schema_version": "omega.oears.package_export_manifest.v0",
        "export_id": export_id,
        "job_id": job_id,
        "package_id": pkg_id,
        "paper_stem": stem,
        "paper_root": str(root),
        "tree_sha256": tree_hash,
        "file_count": len(file_entries),
        "total_bytes": total,
        "files": file_entries,
        "created_at_utc": created,
        "authority_effect": "None",
        "claims_global_green": False,
        "sprint": "sprint-ort-oears-v1-s6",
        "note": "Manifest is diagnostic; ZIP is not a release promotion.",
    }
    if extra_manifest:
        # Do not allow authority smuggling
        extra = dict(extra_manifest)
        extra.pop("authority_effect", None)
        extra.pop("claims_global_green", None)
        manifest["extra"] = extra

    with zipfile.ZipFile(dest, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for f in files:
            rel = f.relative_to(root).as_posix()
            zf.write(f, arcname=rel)
        zf.writestr(
            "oears_export_manifest.json",
            json.dumps(manifest, indent=2, sort_keys=True) + "\n",
        )

    zip_bytes = dest.read_bytes()
    zip_hash = hashlib.sha256(zip_bytes).hexdigest()

    return ExportReceipt(
        export_id=export_id,
        job_id=job_id,
        package_id=pkg_id,
        paper_stem=stem,
        paper_root=str(root),
        zip_path=str(dest.resolve()),
        tree_sha256=tree_hash,
        zip_sha256=zip_hash,
        file_count=len(file_entries),
        total_bytes=total,
        created_at_utc=created,
    )
