"""Claude / Codex / Antigravity skill package byte parity for Tier A skills."""

from __future__ import annotations

import hashlib
from pathlib import Path

import pytest

# repo root is 3 levels up: omega_engine_py / omega_runtimes / tests / <file>.
REPO = Path(__file__).resolve().parents[3]
HOSTS = (
    REPO / ".claude" / "skills",
    REPO / ".codex" / "skills",
    REPO / ".agents" / "skills",
)
SKILLS = (
    "lib-literature-lookup",
    "lib-hypothesis-tree",
    "lib-skill-admission-hygiene",
    "lib-coda-librarian",
)


def _files(skill_dir: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    for p in skill_dir.rglob("*"):
        if not p.is_file():
            continue
        if "__pycache__" in p.parts or p.suffix in {".pyc", ".pyo"}:
            continue
        rel = p.relative_to(skill_dir).as_posix()
        # Compare CONTENT parity, not raw bytes: git normalizes line endings per
        # host tree (.agents is checked out LF, .claude/.codex/.grok CRLF), so a
        # raw-byte hash always "drifts" even when the skill content is identical.
        data = p.read_bytes().replace(b"\r\n", b"\n").replace(b"\r", b"\n")
        out[rel] = hashlib.sha256(data).hexdigest()
    return out


@pytest.mark.parametrize("skill", SKILLS)
def test_skill_identical_across_hosts(skill: str) -> None:
    trees = []
    for host in HOSTS:
        skill_dir = host / skill
        assert skill_dir.is_dir(), f"missing {skill_dir}"
        trees.append(_files(skill_dir))
    base = trees[0]
    assert base, f"no files in {HOSTS[0] / skill}"
    for other, host in zip(trees[1:], HOSTS[1:]):
        assert other == base, f"{skill} parity fail vs {host}: {set(base) ^ set(other)}"


def test_executable_logic_owned_by_upper_layers() -> None:
    """OS and network orchestration live above the research engine."""
    pipelines = REPO / "omega_engine_py" / "omega_pipelines"
    runtimes = REPO / "omega_engine_py" / "omega_runtimes"
    assert (runtimes / "literature_lookup.py").is_file()
    assert (pipelines / "hypothesis_tree.py").is_file()
    assert (pipelines / "skill_admission.py").is_file()
    assert (pipelines / "coda_librarian.py").is_file()
