"""Package ZIP export and digest generation (Clean Architecture Use Case)."""

from __future__ import annotations

import hashlib
import zipfile
from pathlib import Path


class PackageExporterUseCase:
    """Creates ZIP snapshots of paper roots and generates SHA-256 tree digests."""

    def export_package(
        self,
        paper_root: Path,
        dest_zip: Path,
        package_id: str = "default_package",
    ) -> Path:
        dest_zip.parent.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(dest_zip, "w", zipfile.ZIP_DEFLATED) as zf:
            if paper_root.is_dir():
                for p in paper_root.rglob("*"):
                    if p.is_file():
                        zf.write(p, p.relative_to(paper_root))
            elif paper_root.is_file():
                zf.write(paper_root, paper_root.name)
        return dest_zip

    def compute_sha256(self, file_path: Path) -> str:
        h = hashlib.sha256()
        with open(file_path, "rb") as f:
            while chunk := f.read(8192):
                h.update(chunk)
        return h.hexdigest()
