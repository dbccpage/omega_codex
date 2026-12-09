"""Deterministic validation and OpenObstruction finding emission for inventory."""

from __future__ import annotations

import hashlib
import json
from collections import Counter
from typing import Any

from anomalon.omega_engine.operations.domain.packaging.inventory_models import (
    ASSET_DISPOSITIONS,
    MALFORMED_CLAUDE_AGENTS,
    POLICY,
    RULE_DISPOSITIONS,
    SCHEMA_VERSION,
)


def _finding(
    code: str, path: str, message: str, *, blocking: bool | None = None
) -> dict[str, Any]:
    if blocking is None:
        return {
            "code": code,
            "path": path,
            "terminal": "OpenObstruction",
            "message": message,
        }
    return {
        "code": code,
        "path": path,
        "terminal": "OpenObstruction",
        "blocking": blocking,
        "message": message,
    }


def _append_duplicate_identity_errors(
    assets: list[dict[str, Any]],
    rules: list[dict[str, Any]],
    errors: list[dict[str, Any]],
) -> None:
    groups = (
        ("duplicate-asset-path", "path", assets),
        ("duplicate-asset-id", "asset_id", assets),
        ("duplicate-rule-id", "rule_id", rules),
    )
    for key, field, records in groups:
        counts = Counter(str(record[field]).casefold() for record in records)
        for value, count in sorted(counts.items()):
            if count > 1:
                errors.append(
                    _finding(key, value, f"Deterministic identity occurs {count} times.")
                )


def _append_asset_errors(asset: dict[str, Any], errors: list[dict[str, Any]]) -> None:
    historical_external_local = (
        asset["disposition"] == "ExternalLocal"
        and asset.get("observed_from") == "prior-lock-observation"
    )
    if not asset["exists"] and not historical_external_local:
        errors.append(
            _finding(
                "missing-source-asset",
                asset["path"],
                "Discovered source path is absent from the worktree.",
            )
        )
    if asset["disposition"] not in ASSET_DISPOSITIONS:
        errors.append(
            _finding(
                "invalid-asset-disposition",
                asset["path"],
                "Asset disposition is outside the closed A00 vocabulary.",
            )
        )
    if asset["disposition"] in {"Quarantine", "Archive"} and not asset.get(
        "containment_target"
    ):
        errors.append(
            _finding(
                "missing-containment-target",
                asset["path"],
                "Contained asset has no deterministic target.",
            )
        )


def _append_known_asset_warnings(asset: dict[str, Any], warnings: list[dict[str, Any]]) -> None:
    if asset["path"] == ".claude/hooks/pre_tool_guard.ts":
        warnings.append(
            _finding(
                "known-hook-bypass-surface",
                asset["path"],
                "Known bypass analysis remains open; A00 does not rewrite this hook.",
                blocking=False,
            )
        )
    if asset["path"] == ".claude/settings.local.json":
        warnings.append(
            _finding(
                "unattested-local-provider-permissions",
                asset["path"],
                "Effective local provider permissions and configuration are unattested; mutation activation remains refused.",
                blocking=False,
            )
        )
    if asset["path"] == ".claude/mcp.json":
        warnings.append(
            _finding(
                "unattested-external-local-mcp-profile",
                asset["path"],
                "External-local MCP profile and endpoint provenance are unattested; mutation activation remains refused.",
                blocking=False,
            )
        )


def _append_asset_warnings(asset: dict[str, Any], warnings: list[dict[str, Any]]) -> None:
    malformed_merge = (
        asset["provider"] == "claude"
        and asset["surface"] == "agent"
        and asset["name"] in MALFORMED_CLAUDE_AGENTS
        and asset["disposition"] == "Merge"
    )
    if malformed_merge:
        warnings.append(
            _finding(
                "malformed-claude-agent-metadata",
                asset["path"],
                "Known double-frontmatter source remains merge-only in A00.",
                blocking=False,
            )
        )
    _append_known_asset_warnings(asset, warnings)


def _append_rule_findings(
    rule: dict[str, Any],
    errors: list[dict[str, Any]],
    warnings: list[dict[str, Any]],
) -> None:
    if rule["disposition"] not in RULE_DISPOSITIONS:
        errors.append(
            _finding(
                "invalid-rule-disposition",
                rule["source_path"],
                "Rule disposition is outside the closed A00 vocabulary.",
            )
        )
    if rule["disposition_basis"] == "unreviewed-heuristic-candidate":
        warnings.append(
            _finding(
                "unreviewed-rule-polarity-candidate",
                rule["source_path"],
                (
                    "Quarantined rule matched the broad authority/mutation heuristic "
                    "but has no reviewed polarity override; it remains Historical."
                ),
                blocking=False,
            )
        )


def _append_spine_warnings(
    spine_bindings: list[dict[str, Any]], warnings: list[dict[str, Any]]
) -> None:
    for binding in spine_bindings:
        if not binding["consumer_asset_ids"]:
            warnings.append(
                _finding(
                    "spine-without-consumer",
                    binding["path"],
                    "No tracked or inventoried text consumer references this spine.",
                    blocking=False,
                )
            )


def _validate(
    assets: list[dict[str, Any]],
    rules: list[dict[str, Any]],
    errors: list[dict[str, Any]],
    coverage: dict[str, int],
    spine_bindings: list[dict[str, Any]],
) -> dict[str, Any]:
    warnings: list[dict[str, Any]] = []
    _append_duplicate_identity_errors(assets, rules, errors)
    for asset in assets:
        _append_asset_errors(asset, errors)
        _append_asset_warnings(asset, warnings)
    for rule in rules:
        _append_rule_findings(rule, errors, warnings)
    _append_spine_warnings(spine_bindings, warnings)
    errors = sorted(
        errors, key=lambda item: (item["code"], item["path"], item["message"])
    )
    warnings = sorted(
        warnings, key=lambda item: (item["code"], item["path"], item["message"])
    )
    return {
        "schema_version": SCHEMA_VERSION,
        "phase": "A00",
        "status": "PASS" if not errors else "FAIL",
        "authority_claim": "None",
        "counts": {
            "assets": len(assets),
            "rules": len(rules),
            "errors": len(errors),
            "warnings": len(warnings),
        },
        "rule_coverage": coverage,
        "errors": errors,
        "warnings": warnings,
        "open_obstructions": sorted(
            [*errors, *warnings], key=lambda item: (item["path"], item["code"])
        ),
    }


def _policy_sha256() -> str:
    return hashlib.sha256(
        json.dumps(POLICY, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


def _lock_manifest_sha256(entries: list[dict[str, Any]]) -> str:
    manifest = "".join(
        json.dumps(entry, sort_keys=True, separators=(",", ":")) + "\n"
        for entry in entries
    ).encode("utf-8")
    return hashlib.sha256(manifest).hexdigest()


def _overlay_error(code: str, path: str, message: str) -> dict[str, Any]:
    return {
        "code": code,
        "path": path,
        "terminal": "OpenObstruction",
        "message": message,
    }
