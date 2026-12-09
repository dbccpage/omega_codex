# -*- coding: utf-8 -*-
"""Tests for package ZIP exporter and digest generator.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/packaging/)
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import zipfile
from pathlib import Path

from anomalon.omega_engine.operations.use_cases.packaging.package_exporter import (
    PackageExporterUseCase,
)


def test_export_package_directory(tmp_path: Path) -> None:
    """export_package bundles an entire directory into a zip archive with relative paths."""
    src_dir = tmp_path / "paper_source"
    src_dir.mkdir()
    (src_dir / "index.md").write_bytes(b"# Title\n")
    sub_dir = src_dir / "figures"
    sub_dir.mkdir()
    (sub_dir / "chart.svg").write_bytes(b"<svg></svg>\n")

    out_zip = tmp_path / "dist" / "paper.zip"
    exporter = PackageExporterUseCase()
    result = exporter.export_package(src_dir, out_zip, package_id="test_pkg")

    assert result == out_zip
    assert out_zip.is_file()

    with zipfile.ZipFile(out_zip, "r") as zf:
        namelist = set(zf.namelist())
        assert "index.md" in namelist
        assert "figures/chart.svg" in namelist or "figures\\chart.svg" in namelist
        assert zf.read("index.md") == b"# Title\n"


def test_export_package_single_file(tmp_path: Path) -> None:
    """export_package handles single file target by bundling it under its filename."""
    single_file = tmp_path / "standalone.txt"
    single_file.write_bytes(b"content\n")

    out_zip = tmp_path / "single.zip"
    exporter = PackageExporterUseCase()
    result = exporter.export_package(single_file, out_zip)

    assert result == out_zip
    with zipfile.ZipFile(out_zip, "r") as zf:
        assert zf.namelist() == ["standalone.txt"]
        assert zf.read("standalone.txt") == b"content\n"


def test_compute_sha256_matches_standard_hash(tmp_path: Path) -> None:
    """compute_sha256 computes byte-accurate SHA-256 for small and multi-chunk files."""
    test_file = tmp_path / "data.bin"
    # Create content larger than 8192 byte buffer to exercise loop
    content = b"a" * 20000 + b"b" * 1000
    test_file.write_bytes(content)

    expected_sha256 = hashlib.sha256(content).hexdigest()
    exporter = PackageExporterUseCase()
    assert exporter.compute_sha256(test_file) == expected_sha256
