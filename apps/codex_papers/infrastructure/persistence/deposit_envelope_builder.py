"""Hermetic Zenodo Deposit Envelope Builder and Checksum Manifest Generator.

Enforces deposit envelope purity (goo-deposit-envelope-purity-gate) by excluding
internal test artifacts, legacy migration folders, and cache directories.
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import zipfile
from pathlib import Path
from typing import Any, Dict, List

from ...domain.models.paper_spec import MonographEnvelope
from ...domain.ports.render_export_port import PdfCompileOutcome, RenderExportPort

EXCLUDED_PURITY_PATTERNS = {
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".git",
    ".venv",
    ".lake",
    "build",
    "dist",
    ".DS_Store",
    "scratch",
    "temp",
    ".coverage",
}

EXCLUDED_PURITY_SUFFIXES = {
    ".pyc",
    ".pyo",
    ".zip",
    ".sha256",
}

CANONICAL_ZIP_DATE = (2026, 9, 27, 12, 0, 0)


class DepositEnvelopeBuilder(RenderExportPort):
    """Adapter for rendering monographs, packaging zip bundles, and generating manifests."""

    def render_markdown(self, monograph: MonographEnvelope) -> str:
        lines: List[str] = [
            "---",
            f"title: \"{monograph.title}\"",
            f"version: \"{monograph.version}\"",
            f"license: \"{monograph.license}\"",
            f"authority_effect: \"{monograph.authority_effect}\"",
            f"keywords: [{', '.join(monograph.keywords)}]",
            "---",
            "",
            f"# {monograph.title}",
            "",
            "## Abstract",
            "",
            monograph.abstract,
            "",
        ]

        for sec in monograph.sections:
            hashes = "#" * sec.level
            lines.append(f"{hashes} {sec.title}")
            lines.append("")
            lines.append(sec.content)
            lines.append("")
            for subsec in sec.subsections:
                sub_hashes = "#" * subsec.level
                lines.append(f"{sub_hashes} {subsec.title}")
                lines.append("")
                lines.append(subsec.content)
                lines.append("")

        return "\n".join(lines)

    def compile_pdf(self, markdown_content: str, output_path: str) -> PdfCompileOutcome:
        pandoc = shutil.which("pandoc")
        xelatex = shutil.which("xelatex")
        if pandoc is None or xelatex is None:
            return PdfCompileOutcome("PDF_COMPILER_UNAVAILABLE", None)

        out = Path(output_path)
        try:
            out.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(prefix=".pdf-build-", dir=out.parent) as temp_dir:
                staging = Path(temp_dir)
                source = staging / "paper.md"
                candidate = staging / "paper.pdf"
                source.write_text(markdown_content, encoding="utf-8")
                completed = subprocess.run(
                    [pandoc, "--from=markdown", "--pdf-engine", xelatex,
                     "--output", str(candidate), str(source)],
                    check=False,
                    capture_output=True,
                    timeout=120,
                )
                if completed.returncode != 0:
                    return PdfCompileOutcome("PDF_COMPILE_FAILED", completed.returncode)
                if not candidate.is_file():
                    return PdfCompileOutcome("PDF_OUTPUT_NOT_PDF", completed.returncode)
                with candidate.open("rb") as stream:
                    if stream.read(5) != b"%PDF-":
                        return PdfCompileOutcome("PDF_OUTPUT_NOT_PDF", completed.returncode)
                os.replace(candidate, out)
                return PdfCompileOutcome("PDF_COMPILED", completed.returncode)
        except (OSError, subprocess.TimeoutExpired):
            return PdfCompileOutcome("PDF_COMPILE_FAILED", None)

    def create_deposit_zip(self, source_dir: str, target_zip_path: str) -> str:
        s_path = Path(source_dir)
        t_path = Path(target_zip_path)
        t_path.parent.mkdir(parents=True, exist_ok=True)

        files_to_zip: List[Path] = []
        for root, dirs, files in os.walk(s_path):
            dirs[:] = [d for d in dirs if d not in EXCLUDED_PURITY_PATTERNS]
            for f in files:
                p = Path(root) / f
                if f not in EXCLUDED_PURITY_PATTERNS and p.suffix not in EXCLUDED_PURITY_SUFFIXES:
                    files_to_zip.append(p)

        # Include SHA256SUMS if present
        sha_file = s_path / "SHA256SUMS"
        if sha_file.is_file() and sha_file not in files_to_zip:
            files_to_zip.append(sha_file)

        # Strict ordinal sorting for deterministic zipping
        files_to_zip.sort(key=lambda p: str(p.relative_to(s_path)).replace("\\", "/").encode("utf-8"))

        with zipfile.ZipFile(t_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
            for file_path in files_to_zip:
                arcname = str(file_path.relative_to(s_path)).replace("\\", "/")
                info = zipfile.ZipInfo(arcname, date_time=CANONICAL_ZIP_DATE)
                info.compress_type = zipfile.ZIP_DEFLATED
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                zf.writestr(info, file_path.read_bytes())

        # Compute SHA-256 of resulting zip
        zip_bytes = t_path.read_bytes()
        return hashlib.sha256(zip_bytes).hexdigest()

    def generate_sha256sums(self, target_dir: str) -> Dict[str, str]:
        p = Path(target_dir)
        manifest: Dict[str, str] = {}
        for root, dirs, files in os.walk(p):
            dirs[:] = [d for d in dirs if d not in EXCLUDED_PURITY_PATTERNS]
            for f in sorted(files):
                full_path = Path(root) / f
                if (
                    f == "SHA256SUMS"
                    or f in EXCLUDED_PURITY_PATTERNS
                    or full_path.suffix in EXCLUDED_PURITY_SUFFIXES
                ):
                    continue
                rel_path = str(full_path.relative_to(p)).replace("\\", "/")
                data = full_path.read_bytes()
                manifest[rel_path] = hashlib.sha256(data).hexdigest()
        return manifest

    def materialize_dag_deposit(
        self,
        *,
        out_dir: str,
        slug: str,
        zip_name: str,
        payload_files: Dict[str, bytes],
        compile_output_dict: Dict[str, Any],
    ) -> str:
        out_path = Path(out_dir).resolve()
        out_path.mkdir(parents=True, exist_ok=True)
        for stale_zip in out_path.glob("*.zip"):
            stale_zip.unlink()

        files_map: Dict[str, bytes] = dict(payload_files)
        for rel, data in sorted(files_map.items()):
            target = out_path / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)

        compile_json_bytes = (
            json.dumps(compile_output_dict, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
        ).encode("utf-8")
        (out_path / "compile_output.json").write_bytes(compile_json_bytes)
        files_map["compile_output.json"] = compile_json_bytes

        manifest_lines = [
            f"{hashlib.sha256(files_map[rel]).hexdigest()}  {rel}"
            for rel in sorted(files_map, key=lambda s: s.encode("utf-8"))
        ]
        manifest_bytes = ("\n".join(manifest_lines) + "\n").encode("utf-8")
        (out_path / "MANIFEST.sha256").write_bytes(manifest_bytes)

        sums_map = dict(files_map)
        sums_map["MANIFEST.sha256"] = manifest_bytes
        sums_lines = [
            f"{hashlib.sha256(sums_map[rel]).hexdigest()}  {rel}"
            for rel in sorted(sums_map, key=lambda s: s.encode("utf-8"))
        ]
        sums_bytes = ("\n".join(sums_lines) + "\n").encode("utf-8")
        (out_path / "SHA256SUMS").write_bytes(sums_bytes)

        zip_files = dict(sums_map)
        zip_files["SHA256SUMS"] = sums_bytes
        zip_path = out_path / zip_name
        with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
            for rel in sorted(zip_files, key=lambda s: s.encode("utf-8")):
                info = zipfile.ZipInfo(f"{slug}/{rel}", date_time=CANONICAL_ZIP_DATE)
                info.compress_type = zipfile.ZIP_DEFLATED
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                zf.writestr(info, zip_files[rel])

        return hashlib.sha256(zip_path.read_bytes()).hexdigest()
