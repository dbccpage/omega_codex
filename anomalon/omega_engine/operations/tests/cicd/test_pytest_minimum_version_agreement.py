"""pytest is a dev-only dependency, and every file that states its minimum agrees.

AuthorityEffect: None. This reads three configuration files and compares them.
"""

from __future__ import annotations

import configparser
import re
import tomllib
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
_MIN = re.compile(r"^\s*pytest\s*>=\s*([0-9][0-9A-Za-z.]*)\s*$")


def _toml(name: str) -> dict:
    return tomllib.loads((REPO / name).read_text(encoding="utf-8"))


def _pytest_requirement(requirements: list[str]) -> list[str]:
    return [r for r in requirements if re.match(r"^\s*pytest\s*[<>=!~]", r)]


def test_pytest_is_not_a_runtime_dependency() -> None:
    runtime = _toml("pyproject.toml")["project"]["dependencies"]
    assert _pytest_requirement(runtime) == []


def test_pytest_minimum_agrees_across_pyproject_pytest_ini_and_pixi() -> None:
    pyproject = _toml("pyproject.toml")
    dev = _pytest_requirement(pyproject["project"]["optional-dependencies"]["dev"])
    assert len(dev) == 1, dev
    match = _MIN.match(dev[0])
    assert match, dev[0]
    pyproject_min = match.group(1)

    parser = configparser.ConfigParser()
    parser.read(REPO / "pytest.ini", encoding="utf-8")
    ini_min = parser["pytest"]["minversion"].strip()

    pixi_spec = _toml("pixi.toml")["feature"]["dev"]["dependencies"]["pytest"]
    pixi_match = re.match(r"^>=\s*([0-9][0-9A-Za-z.]*)$", pixi_spec.strip())
    assert pixi_match, pixi_spec
    pixi_min = pixi_match.group(1)

    assert pyproject_min == ini_min == pixi_min, (pyproject_min, ini_min, pixi_min)
