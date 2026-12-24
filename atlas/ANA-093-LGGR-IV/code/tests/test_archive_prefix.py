"""The deposit archive prefix is a stable publication id."""

from __future__ import annotations

import importlib.util
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def _load_builder():
    path = ROOT / "scripts" / "build_deposit_zip.py"
    spec = importlib.util.spec_from_file_location("lggr_iv_build_deposit_zip", path)
    if spec is None or spec.loader is None:
        raise RuntimeError("could not load build_deposit_zip.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_archive_prefix_is_publication_id(tmp_path: Path) -> None:
    """Zip members use ANA-093-LGGR-IV, and the builder does not read the directory name."""
    source = (ROOT / "scripts" / "build_deposit_zip.py").read_text(encoding="utf-8")
    assert "prefix = ROOT.name" not in source
    module = _load_builder()
    assert module.PUBLICATION_ID == "ANA-093-LGGR-IV"
    out = tmp_path / "deposit.zip"
    module.build_archive(out, [("LICENSE", "unused")])
    with zipfile.ZipFile(out) as archive:
        names = archive.namelist()
    assert names == [
        "ANA-093-LGGR-IV/LICENSE",
        "ANA-093-LGGR-IV/SHA256SUMS",
    ]
