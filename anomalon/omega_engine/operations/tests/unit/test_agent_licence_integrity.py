"""Every typed frontmatter agent licence resolves identically on every host.

The YAML fields are authoritative. Compatibility slices are generated from
them, and body prose cannot silently introduce a second licence source.
"""

from __future__ import annotations

import pathlib
import re

import pytest

from anomalon.omega_engine.operads.infrastructure.fs_reader import (
    FRONTMATTER_REGEX,
    parse_skill_frontmatter,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
HOSTS = (".agents", ".claude", ".codex")
CANON = REPO_ROOT / ".agents"

def _skill_dirs(host: str) -> set[str]:
    return {p.parent.name for p in (REPO_ROOT / host / "skills").glob("*/SKILL.md")}


def _agent_files(host: str) -> list[pathlib.Path]:
    return sorted((REPO_ROOT / host / "agents").glob("*.md"))


def _licences(path: pathlib.Path) -> list[str]:
    """Parsed the way the production estate reader parses them."""
    meta = parse_skill_frontmatter(path.read_text(encoding="utf-8", errors="strict"))
    value = meta.get("licensed_skills")
    return value if isinstance(value, list) else []


def _colours(path: pathlib.Path) -> list[str]:
    meta = parse_skill_frontmatter(path.read_text(encoding="utf-8", errors="strict"))
    value = meta.get("licensed_colours")
    return value if isinstance(value, list) else []


def test_the_estate_has_agents_and_skills():
    assert _agent_files(".agents"), "no agent manifests found"
    assert _skill_dirs(".agents"), "no skill packages found"


@pytest.mark.parametrize("host", HOSTS)
def test_every_licence_names_a_skill_that_exists(host: str):
    skills = _skill_dirs(host)
    agents = {p.stem for p in _agent_files(host)}
    unresolved: list[str] = []
    for manifest in _agent_files(host):
        for skill in _licences(manifest):
            if skill not in skills:
                why = "is an agent, not a skill" if skill in agents else "does not exist"
                unresolved.append(f"{host}/{manifest.name}: {skill!r} {why}")
    assert unresolved == [], "\n".join(unresolved)


@pytest.mark.parametrize("host", HOSTS)
def test_every_agent_licenses_at_least_one_skill(host: str):
    """An agent licensing nothing can dispatch nothing.

    The replay harness gates execution on membership of this list, so an empty
    one is a silently inert agent rather than an unrestricted one.
    """
    empty = [
        f"{host}/{m.name}" for m in _agent_files(host) if not _licences(m)
    ]
    assert empty == [], "\n".join(empty)


def test_frontmatter_is_the_only_agent_licence_source():
    offenders = []
    for manifest in _agent_files(".agents"):
        text = manifest.read_text(encoding="utf-8", errors="replace")
        meta = parse_skill_frontmatter(text)
        match = FRONTMATTER_REGEX.match(text)
        body = text[match.end() :] if match is not None else text
        if "skills" in meta or re.search(
            r"(?m)^\s*licensed_skills\s*(?:=|:)", body
        ):
            offenders.append(manifest.name)
    assert offenders == [], (
        "declare licences only as typed frontmatter `licensed_skills`: "
        f"{offenders}"
    )


def test_all_four_hosts_declare_the_same_licences():
    """Agent manifests are mirrored; a fix applied to one host is a drift bug."""
    canon = {m.name: _licences(m) for m in _agent_files(".agents")}
    drift: list[str] = []
    for host in HOSTS[1:]:
        mirror = {m.name: _licences(m) for m in _agent_files(host)}
        for name, licences in canon.items():
            if name not in mirror:
                drift.append(f"{host} is missing {name}")
            elif mirror[name] != licences:
                drift.append(f"{host}/{name}: {mirror[name]} != canon {licences}")
    assert drift == [], "\n".join(drift)


def test_all_four_hosts_declare_the_same_colour_ceilings():
    canon = {m.name: _colours(m) for m in _agent_files(".agents")}
    for host in HOSTS[1:]:
        mirror = {m.name: _colours(m) for m in _agent_files(host)}
        assert mirror == canon


def test_the_two_repaired_manifests_stay_repaired():
    """Named regressions, so a revert reads as a failure rather than a silence."""
    ooutwire_path = CANON / "agents/ooutwire.md"
    if not ooutwire_path.exists():
        ooutwire_path = CANON / "agents/meekers.md"
    ooutwire = _licences(ooutwire_path)
    assert "ow-directorate-circus" in ooutwire
    assert "ow-bureau-mole-hunting" in ooutwire
    assert len(ooutwire) == 6
    assert _colours(ooutwire_path) == ["Audit", "State"]
