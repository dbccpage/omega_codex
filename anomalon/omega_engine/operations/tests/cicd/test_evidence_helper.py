"""Tests for caller-selected receipt output paths."""

from __future__ import annotations

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.infrastructure.cicd.storage import get_receipt_path


def test_get_receipt_path_creates_only_the_caller_selected_directory(tmp_path: Path) -> None:
    output_dir = tmp_path / "operator-receipts"

    path = get_receipt_path(output_dir, "result.json")

    assert path == output_dir / "result.json"
    assert output_dir.is_dir()


@pytest.mark.parametrize("filename", ("", ".", "..", "nested/result.json", "..\\result.json", "/tmp/result.json"))
def test_get_receipt_path_refuses_a_nonlocal_filename(tmp_path: Path, filename: str) -> None:
    with pytest.raises(ValueError, match="one nonempty relative path component"):
        get_receipt_path(tmp_path, filename)
