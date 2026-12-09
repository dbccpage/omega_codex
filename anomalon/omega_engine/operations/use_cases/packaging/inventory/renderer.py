"""Inventory construction, output formatting, writing, and byte checking."""

from __future__ import annotations

import hashlib
import json
import re
from collections import Counter
from pathlib import Path, PurePosixPath
from typing import Any, Iterable

from anomalon.omega_engine.operations.domain.packaging.inventory_models import (
    CANONICAL_LF_HASH_MODE,
    CLAUDE_PRESERVED_ORIGINAL_TARGET,
    LOCK_SELF_VERIFICATION_NOTE,
    MALFORMED_CLAUDE_AGENTS,
    OUTPUT_NAMES,
    POLICY,
    QUARANTINE_AGENTS,
    QUARANTINE_SKILLS,
    RULE_DISPOSITIONS,
    SCHEMA_VERSION,
    SENSITIVE_KEY_RE,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.classifier import (
    _asset_disposition,
    _classify,
    _containment_target,
    _content_hash_mode,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.git_utils import (
    _canonical_text_bytes,
    _discover_base_paths,
    _hash_material,
    _is_excluded,
    _is_text_path,
    _line_count,
    _relative_if_inside,
    _resolve_source_head,
    _stable_id,
    _tracked_paths,
    _worktree_dirty,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.markdown_parser import (
    narrow_claude_md,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.overlay import (
    _load_prior_containment_overlay,
    _reference_labels,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.rules_extractor import (
    _agent_groups,
    _extract_rules,
    _skill_packages,
    _spine_bindings,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.validator import (
    _lock_manifest_sha256,
    _overlay_error,
    _policy_sha256,
    _validate,
)

try:
    import tomllib
    _TOML_DECODE_ERROR = tomllib.TOMLDecodeError
except ImportError:
    tomllib = None  # type: ignore[assignment]
    _TOML_DECODE_ERROR = ValueError  # type: ignore[assignment]


def _sanitize_key(key: object) -> str:
    rendered = str(key)
    if SENSITIVE_KEY_RE.search(rendered):
        return "<sensitive-key>"
    rendered = re.sub(r"[^A-Za-z0-9_.-]+", "_", rendered).strip("_")
    return rendered[:80] or "<empty-key>"


def _sanitized_top_level_keys(path: str, data: bytes) -> list[str]:
    if not data:
        return []
    keys: Iterable[object] = ()
    try:
        text = data.decode("utf-8-sig")
        suffix = PurePosixPath(path).suffix.lower()
        if suffix == ".json":
            parsed = json.loads(text)
            keys = parsed.keys() if isinstance(parsed, dict) else ()
        elif suffix == ".toml":
            if tomllib is not None:
                parsed = tomllib.loads(text)
                keys = parsed.keys() if isinstance(parsed, dict) else ()
        elif suffix in {".yaml", ".yml"}:
            keys = re.findall(r"^([A-Za-z0-9_.-]+)\s*:", text, re.MULTILINE)
        else:
            keys = re.findall(r"^([A-Za-z0-9_.-]+)\s*[:=]", text, re.MULTILINE)
    except (UnicodeDecodeError, json.JSONDecodeError, _TOML_DECODE_ERROR, ValueError):
        return []
    return sorted({_sanitize_key(key) for key in keys})


def _asset_record(
    root: Path,
    path: str,
    state: dict[str, bool],
    classification: dict[str, str],
    *,
    observed_data: bytes | None = None,
    observed_from: str = "live-worktree",
    physical_storage_path: str | None = None,
    read_live_if_unobserved: bool = True,
) -> tuple[dict[str, Any], bytes | None]:
    target = root / Path(*PurePosixPath(path).parts)
    data = observed_data
    if data is None and read_live_if_unobserved and target.is_file():
        data = target.read_bytes()
    disposition, basis = _asset_disposition(path, classification)
    content_hash_mode = _content_hash_mode(path, disposition)
    receipt_data = _hash_material(data, content_hash_mode) if data is not None else None
    asset: dict[str, Any] = {
        "asset_id": _stable_id("asset", path.casefold()),
        "path": path,
        "observed_from": observed_from,
        "physical_storage_path": physical_storage_path or path,
        "content_hash_mode": content_hash_mode,
        **classification,
        "tracked": bool(state.get("tracked")),
        "ignored": bool(state.get("ignored")),
        "exists": data is not None,
        "sha256": (
            hashlib.sha256(receipt_data).hexdigest()
            if receipt_data is not None
            else None
        ),
        "semantic_sha256": (
            hashlib.sha256(_canonical_text_bytes(data)).hexdigest()
            if data is not None and _is_text_path(path)
            else (hashlib.sha256(data).hexdigest() if data is not None else None)
        ),
        "bytes": len(receipt_data) if receipt_data is not None else None,
        "lines": _line_count(data)
        if data is not None and _is_text_path(path)
        else None,
        "disposition": disposition,
        "disposition_basis": basis,
    }
    if (
        path == ".claude/settings.json"
        or path.startswith(".github/")
        or classification["provider"] == "continue"
    ):
        asset["provider_classification"] = "ProviderSpecific"
    containment_target = _containment_target(path, asset)
    if containment_target:
        asset["containment_target"] = containment_target
    if path == "CLAUDE.md" and data is not None:
        narrowed = narrow_claude_md(data)
        post_state_data = _hash_material(narrowed, CANONICAL_LF_HASH_MODE)
        asset["preserved_original_target"] = CLAUDE_PRESERVED_ORIGINAL_TARGET
        asset["post_state_rule"] = "SupersededLiveSource"
        asset["post_state_hash_mode"] = CANONICAL_LF_HASH_MODE
        asset["expected_post_sha256"] = hashlib.sha256(post_state_data).hexdigest()
        asset["expected_post_bytes"] = len(post_state_data)
    if classification["surface"] == "provider_config" and data is not None:
        asset["sanitized_key_names"] = _sanitized_top_level_keys(path, data)
    return asset, data


def _tracked_text(root: Path, path: str, out_relative: str | None) -> bytes | None:
    if _is_excluded(path, out_relative) or not _is_text_path(path):
        return None
    target = root / Path(*PurePosixPath(path).parts)
    if not target.is_file():
        return None
    try:
        data = target.read_bytes()
    except OSError:
        return None
    if b"\0" in data:
        return None
    return data


def _ensure_consumer_asset(
    root: Path,
    path: str,
    assets_by_path: dict[str, dict[str, Any]],
    data_by_path: dict[str, bytes],
) -> None:
    if path in assets_by_path:
        return
    classification = _classify(path) or {
        "provider": "repository",
        "surface": "consumer",
        "kind": "tracked_consumer",
        "name": PurePosixPath(path).name,
    }
    asset, asset_data = _asset_record(
        root, path, {"tracked": True, "ignored": False}, classification
    )
    assets_by_path[path] = asset
    if asset_data is not None:
        data_by_path[path] = asset_data


def _refresh_consumer_references(
    assets_by_path: dict[str, dict[str, Any]],
    data_by_path: dict[str, bytes],
    spines: list[dict[str, Any]],
) -> None:
    for path, asset in sorted(assets_by_path.items()):
        data = data_by_path.get(path)
        if data is None or b"\0" in data:
            continue
        references = _reference_labels(data, spines)
        if references:
            asset["consumer_references"] = references


def _add_tracked_consumers(
    root: Path,
    out_dir: Path,
    assets_by_path: dict[str, dict[str, Any]],
    data_by_path: dict[str, bytes],
    errors: list[dict[str, Any]],
) -> None:
    out_relative = _relative_if_inside(root, out_dir)
    spines = [asset for asset in assets_by_path.values() if asset["surface"] == "spine"]
    for path in _tracked_paths(root):
        data = _tracked_text(root, path, out_relative)
        if data is None:
            continue
        references = _reference_labels(data, spines)
        if not references:
            continue
        _ensure_consumer_asset(root, path, assets_by_path, data_by_path)
        assets_by_path[path]["consumer_references"] = references
    _refresh_consumer_references(assets_by_path, data_by_path, spines)


def _source_lock(
    assets: list[dict[str, Any]], source: dict[str, Any]
) -> dict[str, Any]:
    entries = [
        {
            key: asset.get(key)
            for key in (
                "asset_id",
                "path",
                "observed_from",
                "physical_storage_path",
                "content_hash_mode",
                "sha256",
                "semantic_sha256",
                "bytes",
                "lines",
                "tracked",
                "ignored",
                "disposition",
                "containment_target",
                "preserved_original_target",
                "post_state_rule",
                "post_state_hash_mode",
                "expected_post_sha256",
                "expected_post_bytes",
            )
            if key in asset
        }
        for asset in assets
    ]

    return {
        "schema_version": SCHEMA_VERSION,
        "phase": "A00",
        "authority_claim": "None",
        "source": source,
        "policy_sha256": _policy_sha256(),
        "source_assets_sha256": _lock_manifest_sha256(entries),
        "asset_count": len(entries),
        "assets": entries,
    }


def _merge_overlay_states(
    states: dict[str, dict[str, bool]],
    overlay: dict[str, dict[str, Any]],
    errors: list[dict[str, Any]],
) -> None:
    for path, record in sorted(overlay.items()):
        prior_state = {
            "tracked": bool(record["tracked"]),
            "ignored": bool(record["ignored"]),
        }
        discovered_state = states.get(path)
        if discovered_state is not None and discovered_state != prior_state:
            errors.append(
                _overlay_error(
                    "overlay-source-metadata-drift",
                    path,
                    "Current Git discovery metadata differs from the prior containment lock.",
                )
            )
            continue
        states[path] = prior_state


def _copy_prior_observation(asset: dict[str, Any], overlay_record: dict[str, Any]) -> None:
    prior_observation = overlay_record.get("prior_observation")
    if not isinstance(prior_observation, dict):
        return
    for field in ("asset_id", "sha256", "semantic_sha256", "bytes", "lines"):
        asset[field] = prior_observation[field]


def _note_overlay_policy_drift(
    path: str,
    asset: dict[str, Any],
    overlay_record: dict[str, Any] | None,
    errors: list[dict[str, Any]],
) -> None:
    if overlay_record is None:
        return
    _copy_prior_observation(asset, overlay_record)
    storage_field = overlay_record["storage_field"]
    policy_drift = asset["disposition"] != overlay_record["prior_disposition"]
    if storage_field is not None:
        policy_drift = (
            policy_drift
            or asset.get(storage_field) != overlay_record["physical_storage_path"]
        )
    if policy_drift:
        errors.append(
            _overlay_error(
                "overlay-policy-target-drift",
                path,
                "Current policy disposition or storage target differs from "
                "verified prior observation.",
            )
        )


def _observed_asset_kwargs(
    path: str, overlay_record: dict[str, Any] | None
) -> dict[str, Any]:
    if overlay_record is None:
        return {
            "observed_data": None,
            "observed_from": "live-worktree",
            "physical_storage_path": path,
            "read_live_if_unobserved": True,
        }
    return {
        "observed_data": overlay_record["data"],
        "observed_from": str(overlay_record["observed_from"]),
        "physical_storage_path": overlay_record["physical_storage_path"],
        "read_live_if_unobserved": not isinstance(
            overlay_record.get("prior_observation"), dict
        ),
    }


def _collect_inventory_assets(
    root: Path,
    states: dict[str, dict[str, bool]],
    overlay: dict[str, dict[str, Any]],
    errors: list[dict[str, Any]],
) -> tuple[dict[str, dict[str, Any]], dict[str, bytes]]:
    assets_by_path: dict[str, dict[str, Any]] = {}
    data_by_path: dict[str, bytes] = {}
    for path, state in sorted(states.items()):
        classification = _classify(path)
        if classification is None:
            errors.append(
                {
                    "code": "unclassified-source",
                    "path": path,
                    "terminal": "OpenObstruction",
                    "message": "Discovered agent-system source has no A00 policy class.",
                }
            )
            continue
        overlay_record = overlay.get(path)
        asset, data = _asset_record(
            root, path, state, classification, **_observed_asset_kwargs(path, overlay_record)
        )
        _note_overlay_policy_drift(path, asset, overlay_record, errors)
        assets_by_path[path] = asset
        if data is not None:
            data_by_path[path] = data
    return assets_by_path, data_by_path


def build_inventory(
    root: Path,
    out_dir: Path,
    *,
    prior_containment_lock: Path | None = None,
    source_head: str | None = None,
) -> dict[str, Any]:
    root = root.resolve()
    out_dir = out_dir.resolve()
    head, head_binding = _resolve_source_head(root, source_head)
    source = {
        "head": head,
        "head_binding": head_binding,
        "worktree_dirty": _worktree_dirty(root),
        "scope_note": POLICY["source_scope_note"],
    }
    overlay: dict[str, dict[str, Any]] = {}
    overlay_errors: list[dict[str, Any]] = []
    if prior_containment_lock is not None:
        overlay, provenance, overlay_errors = _load_prior_containment_overlay(
            root, prior_containment_lock
        )
        source.update(provenance)
    else:
        source["mode"] = "live-worktree-census"

    states = _discover_base_paths(root, _relative_if_inside(root, out_dir))
    errors: list[dict[str, Any]] = [*overlay_errors]
    _merge_overlay_states(states, overlay, errors)
    assets_by_path, data_by_path = _collect_inventory_assets(root, states, overlay, errors)
    _add_tracked_consumers(root, out_dir, assets_by_path, data_by_path, errors)
    assets = sorted(assets_by_path.values(), key=lambda item: item["path"])
    rules, rule_errors, coverage = _extract_rules(assets, data_by_path)
    errors.extend(rule_errors)
    agents = _agent_groups(assets, data_by_path)
    skills = _skill_packages(assets)
    spines = _spine_bindings(assets)
    validation = _validate(assets, rules, errors, coverage, spines)
    counts = {
        "total": len(assets),
        "tracked": sum(bool(asset["tracked"]) for asset in assets),
        "ignored": sum(bool(asset["ignored"]) for asset in assets),
        "by_surface": dict(
            sorted(Counter(asset["surface"] for asset in assets).items())
        ),
        "by_disposition": dict(
            sorted(Counter(asset["disposition"] for asset in assets).items())
        ),
    }
    return {
        "schema_version": SCHEMA_VERSION,
        "phase": "A00",
        "authority_claim": "None",
        "source": source,
        "policy": POLICY,
        "policy_sha256": _policy_sha256(),
        "counts": counts,
        "assets": assets,
        "rules": rules,
        "agent_merge_groups": agents,
        "skill_packages": skills,
        "spines": spines,
        "validation": validation,
        "source_lock": _source_lock(assets, source),
    }


def _envelope(source: dict[str, Any]) -> dict[str, Any]:
    return {
        "schema_version": SCHEMA_VERSION,
        "phase": "A00",
        "authority_claim": "None",
        "source": source,
        "policy_sha256": _policy_sha256(),
    }


def render_outputs(inventory: dict[str, Any]) -> dict[str, bytes]:
    assets = inventory["assets"]
    source = inventory["source"]
    envelope = _envelope(source)
    migration_ledger = [
        {
            key: asset[key]
            for key in (
                "asset_id",
                "path",
                "observed_from",
                "physical_storage_path",
                "content_hash_mode",
                "surface",
                "disposition",
                "disposition_basis",
                "containment_target",
                "preserved_original_target",
                "post_state_rule",
                "post_state_hash_mode",
                "expected_post_sha256",
                "expected_post_bytes",
            )
            if key in asset
        }
        for asset in assets
    ]
    documents: dict[str, Any] = {
        "inventory.json": {
            **envelope,
            "policy": inventory["policy"],
            "counts": inventory["counts"],
            "assets": assets,
            "migration_ledger": migration_ledger,
            "spines": inventory["spines"],
            "open_obstructions": inventory["validation"]["open_obstructions"],
        },
        "agents.yaml": {
            **envelope,
            "policy": {
                "default": "Merge",
                "quarantine": sorted(QUARANTINE_AGENTS),
                "malformed_merge_open_obstruction": sorted(
                    MALFORMED_CLAUDE_AGENTS - QUARANTINE_AGENTS
                ),
            },
            "assets": [asset for asset in assets if asset["surface"] == "agent"],
            "merge_groups": inventory["agent_merge_groups"],
        },
        "skills.yaml": {
            **envelope,
            "policy": {"default": "Retain", "quarantine": sorted(QUARANTINE_SKILLS)},
            "assets": [asset for asset in assets if asset["surface"] == "skill"],
            "packages": inventory["skill_packages"],
        },
        "rules.yaml": {
            **envelope,
            "disposition_vocabulary": list(RULE_DISPOSITIONS),
            "coverage": inventory["validation"]["rule_coverage"],
            "rules": inventory["rules"],
        },
        "hooks.yaml": {
            **envelope,
            "policy": POLICY["hook_overrides"],
            "assets": [
                asset
                for asset in assets
                if asset["surface"] == "hook"
                or asset["path"] == ".claude/settings.json"
            ],
            "open_obstructions": [
                item
                for item in inventory["validation"]["open_obstructions"]
                if item["path"].startswith(".claude/hooks/")
            ],
        },
        "workflows.yaml": {
            **envelope,
            "policy": {
                ".workflows": "Quarantine",
                ".github": "Retain",
                ".github_rules": "ProviderSpecific",
            },
            "assets": [
                asset
                for asset in assets
                if asset["surface"] in {"workflow", "github_instruction"}
            ],
        },
        "validation.json": inventory["validation"],
        "source-assets.lock.json": inventory["source_lock"],
    }
    rendered = {
        name: (
            json.dumps(document, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
        ).encode("utf-8")
        for name, document in documents.items()
        if name != "source-assets.lock.json"
    }
    bound_names = [name for name in OUTPUT_NAMES if name != "source-assets.lock.json"]
    documents["source-assets.lock.json"]["output_bindings"] = {
        "bound_outputs": [
            {
                "path": name,
                "sha256": hashlib.sha256(rendered[name]).hexdigest(),
                "bytes": len(rendered[name]),
            }
            for name in bound_names
        ],
        "self_verification": LOCK_SELF_VERIFICATION_NOTE,
    }
    rendered["source-assets.lock.json"] = (
        json.dumps(
            documents["source-assets.lock.json"],
            indent=2,
            sort_keys=True,
            ensure_ascii=False,
        )
        + "\n"
    ).encode("utf-8")
    return rendered


def _write_outputs(out_dir: Path, rendered: dict[str, bytes]) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    for name in OUTPUT_NAMES:
        target = out_dir / name
        temporary = out_dir / f".{name}.tmp"
        temporary.write_bytes(rendered[name])
        temporary.replace(target)


def _check_outputs(out_dir: Path, rendered: dict[str, bytes]) -> dict[str, Any]:
    findings = []
    for name in OUTPUT_NAMES:
        target = out_dir / name
        if not target.is_file():
            findings.append({"code": "missing-output", "path": name})
        elif target.read_bytes() != rendered[name]:
            findings.append({"code": "output-drift", "path": name})
    return {
        "status": "PASS" if not findings else "FAIL",
        "findings": sorted(findings, key=lambda item: (item["path"], item["code"])),
    }
