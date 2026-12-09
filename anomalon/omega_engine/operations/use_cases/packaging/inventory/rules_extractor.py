"""Rule extraction, agent merging groups, skill packages, and spine bindings."""

from __future__ import annotations

import hashlib
from collections import defaultdict
from pathlib import PurePosixPath
from typing import Any

import tomllib

from anomalon.omega_engine.operations.domain.packaging.inventory_models import (
    CLAUDE_NARROWED_RULE_RANGES,
    MARKDOWN_SUFFIXES,
    REVIEWED_RULE_SHA256_OVERRIDES,
    RULE_SURFACES,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.git_utils import (
    _canonical_text_bytes,
    _stable_id,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.markdown_parser import (
    _codex_instructions,
    markdown_blocks,
)


def _rule_disposition(asset: dict[str, Any], block: dict[str, Any]) -> tuple[str, str]:
    if asset["path"] == "CLAUDE.md":
        overlaps_narrowed_range = any(
            block["source_line"] <= end_line and block["end_line"] >= start_line
            for start_line, end_line in CLAUDE_NARROWED_RULE_RANGES
        )
        if overlaps_narrowed_range:
            return "Narrowed", "deterministic-a00-claude-narrowing"
        return "Retained", "retained-root-instruction"

    parent = asset["disposition"]
    if parent == "Quarantine":
        for disposition, hashes in REVIEWED_RULE_SHA256_OVERRIDES.items():
            if block["sha256"] in hashes:
                bases = {
                    "Refused": "reviewed-unsafe-positive-grant",
                    "Narrowed": "reviewed-narrowed-rule",
                    "Retained": "reviewed-safety-or-bounded-rule",
                    "Historical": "reviewed-historical-rule",
                }
                return disposition, bases[disposition]
        if block["heuristic_review_candidate"]:
            return "Historical", "unreviewed-heuristic-candidate"
        return "Historical", "quarantined-parent-history"
    if parent == "Archive":
        return "Historical", "archived-parent"
    if (
        asset.get("provider_classification") == "ProviderSpecific"
        or parent == "ExternalLocal"
    ):
        return "ProviderSpecific", "provider-specific-parent"
    if parent == "Supersede":
        return "Superseded", "superseded-parent"
    return "Retained", "retained-or-merge-parent"


def _rule_source_text(asset: dict[str, Any], data: bytes) -> tuple[str, int] | None:
    path = asset["path"]
    suffix = PurePosixPath(path).suffix.lower()
    if suffix in MARKDOWN_SUFFIXES:
        try:
            return data.decode("utf-8-sig"), 1
        except UnicodeDecodeError:
            return None
    if asset["surface"] == "agent" and suffix == ".toml":
        return _codex_instructions(data)
    return None


def _rule_record(asset: dict[str, Any], path: str, ordinal: int, block: dict[str, Any]) -> dict[str, Any]:
    disposition, basis = _rule_disposition(asset, block)
    return {
        "rule_id": _stable_id(
            "rule",
            f"{path.casefold()}:{block['source_line']}:{block['end_line']}:{block['kind']}:{block['sha256']}",
        ),
        "asset_id": asset["asset_id"],
        "source_path": path,
        "ordinal": ordinal,
        "block_kind": block["kind"],
        "source_line": block["source_line"],
        "end_line": block["end_line"],
        "sha256": block["sha256"],
        "semantic_bytes": block["semantic_bytes"],
        "heuristic_review_candidate": block["heuristic_review_candidate"],
        "source_semantic_sha256": asset["semantic_sha256"],
        "disposition": disposition,
        "disposition_basis": basis,
    }


def _append_asset_rules(
    asset: dict[str, Any],
    data: bytes,
    rules: list[dict[str, Any]],
    errors: list[dict[str, Any]],
    coverage: dict[str, int],
) -> None:
    path = asset["path"]
    text_and_line = _rule_source_text(asset, data)
    if text_and_line is None:
        if PurePosixPath(path).suffix.lower() in MARKDOWN_SUFFIXES:
            errors.append(
                {
                    "code": "markdown-decode-failed",
                    "path": path,
                    "terminal": "OpenObstruction",
                    "message": "Markdown source is not valid UTF-8.",
                }
            )
        return
    text, source_line = text_and_line
    blocks, covered = markdown_blocks(text, source_line)
    expected = {
        source_line + index for index, line in enumerate(text.splitlines()) if line.strip()
    }
    coverage["sources"] += 1
    coverage["nonblank_lines"] += len(expected)
    coverage["covered_nonblank_lines"] += len(covered & expected)
    if covered != expected:
        errors.append(
            {
                "code": "missing-rule-coverage",
                "path": path,
                "terminal": "OpenObstruction",
                "message": "One or more nonblank Markdown lines lack exactly-once block coverage.",
            }
        )
    for ordinal, block in enumerate(blocks, 1):
        rules.append(_rule_record(asset, path, ordinal, block))


def _extract_rules(
    assets: list[dict[str, Any]], data_by_path: dict[str, bytes]
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, int]]:
    rules: list[dict[str, Any]] = []
    errors: list[dict[str, Any]] = []
    coverage = {"sources": 0, "nonblank_lines": 0, "covered_nonblank_lines": 0}
    for asset in assets:
        if asset["surface"] not in RULE_SURFACES or not asset["exists"]:
            continue
        data = data_by_path.get(asset["path"])
        if data is None:
            continue
        _append_asset_rules(asset, data, rules, errors, coverage)
    return (
        sorted(
            rules,
            key=lambda item: (
                item["source_path"],
                item["source_line"],
                item["rule_id"],
            ),
        ),
        errors,
        coverage,
    )


def _agent_body(asset: dict[str, Any], data: bytes) -> str | None:
    suffix = PurePosixPath(asset["path"]).suffix.lower()
    try:
        text = data.decode("utf-8-sig")
    except UnicodeDecodeError:
        return None
    if suffix == ".toml":
        try:
            value = tomllib.loads(text).get("developer_instructions")
        except tomllib.TOMLDecodeError:
            return None
        return value.strip() if isinstance(value, str) else None
    lines = text.splitlines()
    index = 0
    while index < len(lines) and not lines[index].strip():
        index += 1
    while index < len(lines) and lines[index].strip() == "---":
        closing = next(
            (
                candidate
                for candidate in range(index + 1, len(lines))
                if lines[candidate].strip() == "---"
            ),
            None,
        )
        if closing is None:
            break
        index = closing + 1
        while index < len(lines) and not lines[index].strip():
            index += 1
    return "\n".join(lines[index:]).strip()


def _agent_groups(
    assets: list[dict[str, Any]], data_by_path: dict[str, bytes]
) -> list[dict[str, Any]]:
    grouped: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for asset in assets:
        if asset["surface"] == "agent":
            grouped[asset["name"]].append(asset)
    result = []
    for name, members in sorted(grouped.items()):
        by_provider = {
            member["provider"]: member
            for member in members
            if member["kind"] != "archived_agent"
        }
        bodies: dict[str, str] = {}
        for provider, member in by_provider.items():
            data = data_by_path.get(member["path"])
            if data is None:
                continue
            body = _agent_body(member, data)
            if body is not None:
                bodies[provider] = hashlib.sha256(
                    _canonical_text_bytes(body.encode("utf-8"))
                ).hexdigest()
        result.append(
            {
                "merge_group_id": _stable_id("agent-group", name),
                "name": name,
                "asset_ids": sorted(member["asset_id"] for member in members),
                "providers": sorted({member["provider"] for member in members}),
                "paired": {"claude", "codex"}.issubset(by_provider),
                "body_semantic_equal": (
                    bodies.get("claude") == bodies.get("codex")
                    if {"claude", "codex"}.issubset(bodies)
                    else None
                ),
            }
        )
    return result


def _skill_packages(assets: list[dict[str, Any]]) -> list[dict[str, Any]]:
    grouped: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for asset in assets:
        if asset["surface"] == "skill":
            grouped[(asset["provider"], asset["name"])].append(asset)
    return [
        {
            "package_id": _stable_id("skill-package", f"{provider}:{name}"),
            "provider": provider,
            "name": name,
            "asset_ids": sorted(asset["asset_id"] for asset in members),
            "dispositions": sorted({asset["disposition"] for asset in members}),
        }
        for (provider, name), members in sorted(grouped.items())
    ]


def _spine_bindings(assets: list[dict[str, Any]]) -> list[dict[str, Any]]:
    result = []
    for spine in (asset for asset in assets if asset["surface"] == "spine"):
        label = f"spine:{spine['asset_id']}"
        consumers = [
            asset
            for asset in assets
            if label in asset.get("consumer_references", [])
            and asset["asset_id"] != spine["asset_id"]
        ]
        result.append(
            {
                "spine_asset_id": spine["asset_id"],
                "path": spine["path"],
                "consumer_asset_ids": sorted(asset["asset_id"] for asset in consumers),
                "consumer_paths": sorted(asset["path"] for asset in consumers),
            }
        )
    return result
