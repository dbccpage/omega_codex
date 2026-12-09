"""Classification, asset disposition, and containment target assignment."""

from __future__ import annotations

from pathlib import PurePosixPath
from typing import Any

from anomalon.omega_engine.operations.domain.packaging.inventory_models import (
    ASSET_DISPOSITION_OVERRIDES,
    CANONICAL_LF_HASH_MODE,
    CLAUDE_PRESERVED_ORIGINAL_TARGET,
    CONTAINMENT_TARGET_OVERRIDES,
    QUARANTINE_AGENTS,
    QUARANTINE_SKILLS,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.git_utils import (
    _content_hash_mode,
    _is_excluded,
    _is_text_path,
)


def _agent_name(path: str) -> str:
    stem = PurePosixPath(path).stem
    return "database_dev" if stem == "database" else stem


def _skill_name(path: str) -> str:
    parts = PurePosixPath(path).parts
    marker = parts.index("skills")
    rest = parts[marker + 1 :]
    if not rest:
        return "missing-skill-package"
    if rest[0] == ".archive" and len(rest) > 1:
        return rest[1]
    return rest[0]


def _provider_pair(lower: str) -> str:
    return "claude" if lower.startswith(".claude/") else "codex"


def _classify_agent(path: str, lower: str) -> dict[str, str] | None:
    if lower.startswith(".claude/agents/"):
        kind = "archived_agent" if "/.archive/" in lower else "agent"
        return {
            "provider": "claude",
            "surface": "agent",
            "kind": kind,
            "name": _agent_name(path),
        }
    if lower.startswith(".codex/agents/"):
        return {
            "provider": "codex",
            "surface": "agent",
            "kind": "agent",
            "name": _agent_name(path),
        }
    return None


def _skill_kind(lower: str) -> str:
    if "/_shared/" in lower:
        return "skill_support"
    if "/_templates/" in lower:
        return "skill_template"
    if "/.archive/" in lower:
        return "archived_skill"
    return "skill"


def _classify_skill(path: str, lower: str) -> dict[str, str] | None:
    if not lower.startswith((".claude/skills/", ".codex/skills/")):
        return None
    return {
        "provider": _provider_pair(lower),
        "surface": "skill",
        "kind": _skill_kind(lower),
        "name": _skill_name(path),
    }


def _classify_provider_tree(path: str, lower: str, p: PurePosixPath) -> dict[str, str] | None:
    if lower.startswith((".claude/rules/", ".codex/rules/")):
        return {
            "provider": _provider_pair(lower),
            "surface": "rule",
            "kind": "provider_rule",
            "name": p.stem,
        }
    if lower.startswith(".claude/spines/") or lower.startswith(".codex/spines/"):
        return {
            "provider": _provider_pair(lower),
            "surface": "spine",
            "kind": "spine",
            "name": p.stem,
        }
    if lower.startswith(".claude/hooks/") or lower.startswith(".codex/hooks/"):
        return {
            "provider": _provider_pair(lower),
            "surface": "hook",
            "kind": "provider_hook",
            "name": p.name,
        }
    return None


def _classify_repository_surface(lower: str, p: PurePosixPath) -> dict[str, str] | None:
    if lower.startswith(".githooks/"):
        return {"provider": "git", "surface": "hook", "kind": "git_hook", "name": p.name}
    if lower in {"scripts/install_git_hooks.ps1", "scripts/install_git_hooks.sh"}:
        return {
            "provider": "repository",
            "surface": "hook",
            "kind": "hook_installer",
            "name": p.name,
        }
    if lower.startswith(".github/workflows/"):
        return {
            "provider": "github",
            "surface": "workflow",
            "kind": "github_workflow",
            "name": p.stem,
        }
    if lower.startswith(".github/"):
        return {
            "provider": "github",
            "surface": "github_instruction",
            "kind": "github_instruction",
            "name": p.stem,
        }
    if lower.startswith(".workflows/"):
        return {
            "provider": "legacy",
            "surface": "workflow",
            "kind": "legacy_workflow",
            "name": p.stem,
        }
    if lower.startswith(".continue/mcpservers/"):
        return {
            "provider": "continue",
            "surface": "provider_config",
            "kind": "mcp_config",
            "name": p.name,
        }
    if lower == ".roo/mcp.json":
        return {
            "provider": "roo",
            "surface": "provider_config",
            "kind": "mcp_config",
            "name": p.name,
        }
    return None


def _classify_root_file(path: str, parts: tuple[str, ...], p: PurePosixPath) -> dict[str, str] | None:
    if len(parts) == 2 and parts[0] in {".claude", ".codex"}:
        provider = parts[0][1:]
        local_names = {"mcp.json", "scheduled_tasks.lock", "settings.local.json"}
        if p.name in local_names or ".local." in p.name:
            return {
                "provider": provider,
                "surface": "provider_config",
                "kind": "local_config",
                "name": p.name,
            }
        if p.name == "settings.json":
            return {
                "provider": provider,
                "surface": "provider_config",
                "kind": "provider_settings",
                "name": p.name,
            }
    if p.name in {"CLAUDE.md", "AGENTS.md"}:
        provider = "claude" if p.name == "CLAUDE.md" else "codex"
        return {
            "provider": provider,
            "surface": "rule",
            "kind": "repository_instruction",
            "name": p.name,
        }
    return None


def _classify(path: str) -> dict[str, str] | None:
    p = PurePosixPath(path)
    lower = path.lower()
    return (
        _classify_agent(path, lower)
        or _classify_skill(path, lower)
        or _classify_provider_tree(path, lower, p)
        or _classify_repository_surface(lower, p)
        or _classify_root_file(path, p.parts, p)
    )


def _archived_or_live_disposition(
    path: str, classification: dict[str, str]
) -> tuple[str, str] | None:
    lower = path.lower()
    surface = classification["surface"]
    name = classification["name"]
    if surface in {"agent", "skill"} and "/.archive/" in lower:
        return "Archive", "archived-source"
    if surface == "agent":
        if name in QUARANTINE_AGENTS:
            return "Quarantine", "curated-authority-or-mutation-agent"
        return "Merge", "provider-agent-merge-default"
    if surface == "skill":
        if name in QUARANTINE_SKILLS:
            return "Quarantine", "curated-meta-mutation-skill"
        return "Retain", "active-or-supporting-skill"
    return None


def _config_and_workflow_disposition(
    path: str, classification: dict[str, str]
) -> tuple[str, str]:
    lower = path.lower()
    if path == ".claude/hooks/continuous_stop.ts":
        return "Quarantine", "curated-continuous-mutation-hook"
    if path == ".claude/settings.json":
        return "Retain", "claude-provider-specific-hook-registration"
    if classification["surface"] == "provider_config":
        if classification["provider"] == "continue":
            return "Retain", "provider-specific-assistant-config"
        return "ExternalLocal", "local-machine-configuration"
    if lower.startswith(".github/"):
        return "Retain", "github-provider-specific-surface"
    if lower.startswith(".workflows/"):
        return "Quarantine", "legacy-workflow-containment"
    return "Retain", "a00-retain-default"


def _asset_disposition(path: str, classification: dict[str, str]) -> tuple[str, str]:
    if path in ASSET_DISPOSITION_OVERRIDES:
        return ASSET_DISPOSITION_OVERRIDES[path]
    surfaced = _archived_or_live_disposition(path, classification)
    if surfaced is not None:
        return surfaced
    if classification["surface"] == "spine" and classification["provider"] == "claude":
        return "Quarantine", "ignored-claude-spine-containment"
    return _config_and_workflow_disposition(path, classification)


def _containment_target(path: str, asset: dict[str, Any]) -> str | None:
    if path in CONTAINMENT_TARGET_OVERRIDES:
        return CONTAINMENT_TARGET_OVERRIDES[path]
    disposition = asset["disposition"]
    if disposition not in {"Quarantine", "Archive"}:
        return None
    bucket = "quarantine" if disposition == "Quarantine" else "archive"
    surface = asset["surface"]
    provider = asset["provider"]
    p = PurePosixPath(path)
    if surface == "agent":
        return f".agents/{bucket}/agents/{provider}/{p.name}"
    if surface == "skill":
        parts = p.parts
        marker = parts.index("skills")
        rest = list(parts[marker + 1 :])
        if rest and rest[0] == ".archive":
            rest = rest[1:]
        package = asset["name"]
        package_index = rest.index(package)
        relative = PurePosixPath(*rest[package_index + 1 :]).as_posix()
        suffix = f"/{relative}" if relative != "." else ""
        return f".agents/{bucket}/skills/{package}{suffix}"
    if surface == "spine":
        marker = p.parts.index("spines")
        relative = PurePosixPath(*p.parts[marker + 1 :]).as_posix()
        return f".agents/{bucket}/spines/{provider}/{relative}"
    if path == ".claude/hooks/continuous_stop.ts":
        return ".agents/quarantine/hooks/continuous_stop.ts"
    if path.startswith(".workflows/"):
        relative = path[len(".workflows/") :]
        return f".agents/quarantine/workflows/legacy-dot-workflows/{relative}"
    return None


def _policy_contract(
    path: str, consumer_paths: set[str] | None = None
) -> dict[str, Any] | None:
    """Recompute the closed A00 policy contract for a logical source path."""
    classification = _classify(path)
    if (
        classification is None
        and consumer_paths is not None
        and path in consumer_paths
        and _is_text_path(path)
        and not _is_excluded(path)
    ):
        classification = {
            "provider": "repository",
            "surface": "consumer",
            "kind": "tracked_consumer",
            "name": PurePosixPath(path).name,
        }
    if classification is None:
        return None

    disposition, basis = _asset_disposition(path, classification)
    target_asset: dict[str, Any] = {
        **classification,
        "disposition": disposition,
    }
    preserved_target = CLAUDE_PRESERVED_ORIGINAL_TARGET if path == "CLAUDE.md" else None
    return {
        **classification,
        "disposition": disposition,
        "disposition_basis": basis,
        "content_hash_mode": _content_hash_mode(path, disposition),
        "containment_target": _containment_target(path, target_asset),
        "preserved_original_target": preserved_target,
        "post_state_rule": "SupersededLiveSource" if preserved_target else None,
        "post_state_hash_mode": CANONICAL_LF_HASH_MODE if preserved_target else None,
    }
