"""Every crate and the root package carry the one declared code licence.

A crate that declares its own licence literal can silently diverge from the
workspace; inheritance is the only form this test admits. AuthorityEffect: None.
"""

from __future__ import annotations

import tomllib
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
WORKSPACE = REPO_ROOT / "omega_engine" / "crates_rs" / "Cargo.toml"
CODE_LICENSE = "PolyForm-Noncommercial-1.0.0"
REQUIRED_NOTICE = "Required Notice: Copyright 2026 Jeremy H. Carroll (https://github.com/dbccpage)"


def _workspace() -> dict:
    return tomllib.loads(WORKSPACE.read_text(encoding="utf-8"))["workspace"]


def test_the_workspace_declares_the_code_licence_once() -> None:
    package = _workspace()["package"]
    assert package["license"] == CODE_LICENSE
    assert package["version"] == "0.1.0"


def test_every_member_inherits_licence_and_version() -> None:
    members = _workspace()["members"]
    assert members, "an empty member list would pass while checking nothing"
    literal = []
    for member in members:
        manifest = (WORKSPACE.parent / member / "Cargo.toml").resolve()
        package = tomllib.loads(manifest.read_text(encoding="utf-8"))["package"]
        for key in ("license", "version"):
            if package.get(key) != {"workspace": True}:
                literal.append(f"{manifest.relative_to(REPO_ROOT)}: {key}={package.get(key)!r}")
        if "license-file" in package:
            literal.append(f"{manifest.relative_to(REPO_ROOT)}: license-file")
    assert not literal, "members must inherit, not declare: " + "; ".join(literal)


def test_the_root_licence_is_polyform_with_its_required_notice() -> None:
    text = (REPO_ROOT / "LICENSE").read_text(encoding="utf-8")
    assert text.splitlines()[0] == REQUIRED_NOTICE
    assert "# PolyForm Noncommercial License 1.0.0" in text
    assert REQUIRED_NOTICE in (REPO_ROOT / "NOTICE").read_text(encoding="utf-8")


def test_the_root_python_package_declares_the_same_licence() -> None:
    project = tomllib.loads((REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8"))["project"]
    assert project["license"] == {"text": CODE_LICENSE}
