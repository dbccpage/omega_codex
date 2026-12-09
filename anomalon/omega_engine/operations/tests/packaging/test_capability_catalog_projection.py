from __future__ import annotations

import hashlib
import json
import os
import subprocess
from pathlib import Path

import pytest

from anomalon.omega_engine.operads.domain.capability_catalog_v1 import (
    decode_capability_catalog,
)
from anomalon.omega_engine.operads.infrastructure.capability_catalog_compiler import (
    CatalogCompileRefusal,
    projection_bytes,
    verify_host_projections,
)
from anomalon.omega_engine.operads.infrastructure.typed_contract_compiler import (
    read_typed_package_resource,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
CATALOG_PATH = REPO_ROOT / ".agents/skill_operads/capability_catalog.v1.json"


def _normalized_digest(path: Path) -> str:
    text = path.read_bytes().decode("utf-8", errors="strict")
    normalized = text.replace("\r\n", "\n").replace("\r", "\n").encode("utf-8")
    return hashlib.sha256(normalized).hexdigest()


def _git_paths() -> tuple[str, ...]:
    environment = os.environ.copy()
    environment["GIT_CONFIG_GLOBAL"] = os.devnull
    completed = subprocess.run(
        [
            "git",
            "-C",
            str(REPO_ROOT),
            "ls-files",
            "-z",
            "--",
            ".agents/agents",
            ".agents/skills",
        ],
        check=True,
        capture_output=True,
        env=environment,
    )
    decoded = (
        item.decode("utf-8", errors="strict")
        for item in completed.stdout.split(b"\0")
        if item
    )
    return tuple(sorted(decoded))


def test_catalog_roster_and_digests_replay_from_git_tracked_sources() -> None:
    catalog = decode_capability_catalog(CATALOG_PATH.read_bytes())
    tracked = _git_paths()
    tracked_skills = {
        path.removeprefix(".agents/")
        for path in tracked
        if len(path.split("/")) == 4
        and path.endswith("/SKILL.md")
        and not path.split("/")[2].startswith(("_", "."))
    }
    tracked_agents = {
        path.removeprefix(".agents/")
        for path in tracked
        if len(path.split("/")) == 3 and path.startswith(".agents/agents/")
    }

    assert {item.source_path for item in catalog.skills} == tracked_skills
    assert {item.source_path for item in catalog.agents} == tracked_agents
    for declaration in (*catalog.skills, *catalog.agents):
        assert _normalized_digest(REPO_ROOT / ".agents" / declaration.source_path) == (
            declaration.source_digest
        )
    for skill in catalog.skills:
        for resource in skill.package_resources:
            resource_root = (
                REPO_ROOT / ".agents"
                if resource.path.startswith(("skills/", "agents/"))
                else REPO_ROOT
            )
            raw = (
                read_typed_package_resource(REPO_ROOT, skill.skill_id, resource)
                if resource.path.startswith("intelligence_community/nara/historical/oewas007/research/")
                else (resource_root / resource.path).read_bytes()
            )
            assert len(raw) == resource.byte_length
            assert hashlib.sha256(raw).hexdigest() == resource.sha256


def test_four_host_outputs_are_exact_catalog_projections() -> None:
    catalog = decode_capability_catalog(CATALOG_PATH.read_bytes())
    expected = projection_bytes(catalog)

    for filename, payload in expected.items():
        assert (REPO_ROOT / ".agents/skill_operads" / filename).read_bytes() == payload
        assert (
            REPO_ROOT
            / "anomalon/omega_engine/operads/skill_operad/json"
            / filename
        ).read_bytes() == payload
    signature = json.loads(expected["operad_signature.json"])
    assert all(
        not operation["description"].lower().startswith("canonical skill package for ")
        for operation in signature["operations"]
    )


def test_four_host_projection_entrypoints_are_byte_identical() -> None:
    sources = {
        "compile_operad_signatures.py": (
            REPO_ROOT
            / "anomalon/omega_engine/operads"
            / "infrastructure/host_projection_entrypoint.py"
        ),
        "sync_agent_profiles.py": (
            REPO_ROOT
            / "anomalon/omega_engine/operads"
            / "infrastructure/host_agent_sync_entrypoint.py"
        ),
    }
    for filename, source in sources.items():
        target = (
            REPO_ROOT
            / "anomalon/omega_engine/operads/skill_operad/scripts"
            / filename
        )
        assert target.read_bytes() == source.read_bytes()


def test_one_projection_byte_of_drift_is_refused(tmp_path: Path) -> None:
    catalog = decode_capability_catalog(CATALOG_PATH.read_bytes())
    expected = projection_bytes(catalog)
    root = tmp_path / ".agents/skill_operads"
    root.mkdir(parents=True)
    for filename, payload in expected.items():
        (root / filename).write_bytes(payload)
    target = tmp_path / ".agents/skill_operads/operad_signature.json"
    target.write_bytes(target.read_bytes() + b" ")

    with pytest.raises(CatalogCompileRefusal) as excinfo:
        verify_host_projections(tmp_path, catalog)

    assert excinfo.value.code == "HOST_PROJECTION_DRIFT"


def test_historical_anti_skill_tree_is_untouched() -> None:
    environment = os.environ.copy()
    environment["GIT_CONFIG_GLOBAL"] = os.devnull
    completed = subprocess.run(
        [
            "git",
            "-C",
            str(REPO_ROOT),
            "diff",
            "--name-only",
            "origin/main",
            "--",
            ".agents/anti_skills",
        ],
        check=True,
        capture_output=True,
        env=environment,
    )
    assert completed.stdout == b""
