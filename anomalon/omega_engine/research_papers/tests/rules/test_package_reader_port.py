"""A package behind a custom reader reaches the native rules through that reader.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
from pathlib import Path

from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.domain.rules.packaging_rules import ManifestBijectionRule


class FakePackageReader:
    """Records port calls and never walks a directory."""

    def __init__(self) -> None:
        self.calls: list[tuple[str, str]] = []

    def list_relative_paths(self, package_dir: Path) -> list[str]:
        self.calls.append(("list", str(package_dir)))
        return []

    def is_file(self, package_dir: Path, relative_path: str) -> bool:
        del package_dir
        self.calls.append(("is_file", relative_path))
        return False

    def read_bytes(self, package_dir: Path, relative_path: str) -> bytes:
        del package_dir
        self.calls.append(("read", relative_path))
        raise FileNotFoundError(relative_path)


def test_missing_manifest_is_read_through_the_port_not_walked(monkeypatch) -> None:
    def explode_walk(*args: object, **kwargs: object) -> None:
        del args, kwargs
        raise AssertionError("python code walked the filesystem")

    monkeypatch.setattr(os, "walk", explode_walk)

    reader = FakePackageReader()
    ctx = PaperContext.from_dir(Path("missing_package_not_on_disk"), reader)
    result = ManifestBijectionRule().evaluate(ctx)

    assert not result.passed
    assert ("list", str(ctx.package_dir)) in reader.calls
    assert not any(kind == "read" for kind, _ in reader.calls)
