"""Containment verification orchestrator.

Output binding, prior-lock, live-surface, and finding helpers live in sibling
modules. This module re-exports the names callers and tests import from here.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
from pathlib import Path
from typing import Any

from anomalon.omega_engine.operations.domain.packaging.inventory_models import SCHEMA_VERSION
from anomalon.omega_engine.operations.use_cases.packaging.inventory.classifier import (
    _policy_contract,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.containment_findings import (
    _casefold_spelling_findings as _casefold_spelling_findings,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.containment_findings import (
    _containment_finding,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.git_utils import _hash_material
from anomalon.omega_engine.operations.use_cases.packaging.inventory.live_surfaces import (
    _verify_live_surfaces,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.lock_checks import (
    _verify_containment_root_membership,
    _verify_inventory_lock_membership,
    _verify_locked_file,
    _verify_output_bindings,
    _verify_prior_lock_binding,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.markdown_parser import (
    narrow_claude_md,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.overlay import (
    _filesystem_consumer_paths,
    _safe_repo_relative,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.validator import (
    _lock_manifest_sha256,
    _policy_sha256,
)


def _failed_containment_receipt(
    findings: list[dict[str, str]], checks: dict[str, str]
) -> dict[str, Any]:
    return {
        "schema_version": SCHEMA_VERSION,
        "phase": "A00",
        "receipt_type": "A00ContainmentVerification",
        "authority_claim": "None",
        "status": "FAIL",
        "checks": checks,
        "counts": {
            "lock_assets": 0,
            "retained_assets": 0,
            "external_local_assets": 0,
            "present_external_local_sources": 0,
            "containment_assets": 0,
            "preserved_original_assets": 0,
            "verified_retained_sources": 0,
            "verified_targets": 0,
            "verified_post_state_sources": 0,
            "findings": len(findings),
        },
        "findings": findings,
    }


class _ContainmentAssetRow:
    """One asset row: its findings, the flags it fails, and the counters it advances."""

    __slots__ = (
        "findings",
        "failed_flags",
        "retained_assets",
        "external_local_assets",
        "present_external_local_sources",
        "containment_assets",
        "preserved_original_assets",
        "verified_retained_sources",
        "verified_targets",
        "verified_post_state_sources",
        "added_asset_id",
        "added_path_key",
        "added_path_spelling",
        "added_target_key",
        "added_target_spelling",
    )

    def __init__(
        self,
        findings: list[dict[str, str]],
        failed_flags: tuple[str, ...],
        retained_assets: int,
        external_local_assets: int,
        present_external_local_sources: int,
        containment_assets: int,
        preserved_original_assets: int,
        verified_retained_sources: int,
        verified_targets: int,
        verified_post_state_sources: int,
        added_asset_id: str | None,
        added_path_key: str | None,
        added_path_spelling: str | None,
        added_target_key: str | None,
        added_target_spelling: str | None,
    ) -> None:
        self.findings = findings
        self.failed_flags = failed_flags
        self.retained_assets = retained_assets
        self.external_local_assets = external_local_assets
        self.present_external_local_sources = present_external_local_sources
        self.containment_assets = containment_assets
        self.preserved_original_assets = preserved_original_assets
        self.verified_retained_sources = verified_retained_sources
        self.verified_targets = verified_targets
        self.verified_post_state_sources = verified_post_state_sources
        self.added_asset_id = added_asset_id
        self.added_path_key = added_path_key
        self.added_path_spelling = added_path_spelling
        self.added_target_key = added_target_key
        self.added_target_spelling = added_target_spelling


def _check_containment_asset_row(
    entry: dict[str, Any],
    root: Path,
    consumer_policy_paths: Any,
    seen_asset_ids: set[str],
    seen_paths: set[str],
    seen_targets: set[str],
) -> _ContainmentAssetRow:
    """Judge one lock asset. Flags name only the checks this row fails."""

    row_findings: list[dict[str, str]] = []
    retained_ok = True
    external_local_ok = True
    containment_ok = True
    preserved_ok = True
    post_state_ok = True
    retained_assets = 0
    external_local_assets = 0
    present_external_local_sources = 0
    containment_assets = 0
    preserved_original_assets = 0
    verified_retained_sources = 0
    verified_targets = 0
    verified_post_state_sources = 0
    added_asset_id = None
    added_path_key = None
    added_path_spelling = None
    added_target_key = None
    added_target_spelling = None

    def _row() -> _ContainmentAssetRow:
        failed_flags = tuple(
            name
            for name, ok in (
                ("retained_ok", retained_ok),
                ("external_local_ok", external_local_ok),
                ("containment_ok", containment_ok),
                ("preserved_ok", preserved_ok),
                ("post_state_ok", post_state_ok),
            )
            if not ok
        )
        return _ContainmentAssetRow(
            row_findings,
            failed_flags,
            retained_assets,
            external_local_assets,
            present_external_local_sources,
            containment_assets,
            preserved_original_assets,
            verified_retained_sources,
            verified_targets,
            verified_post_state_sources,
            added_asset_id,
            added_path_key,
            added_path_spelling,
            added_target_key,
            added_target_spelling,
        )

    asset_id = entry.get("asset_id")
    path_value = entry.get("path")
    entry_path = (
        path_value if isinstance(path_value, str) else "source-assets.lock.json"
    )
    if not isinstance(asset_id, str) or not asset_id:
        row_findings.append(
            _containment_finding(
                "invalid-lock-asset-id",
                entry_path,
                "Lock asset identity is missing.",
            )
        )
    elif asset_id.casefold() in seen_asset_ids:
        row_findings.append(
            _containment_finding(
                "duplicate-lock-asset-id",
                entry_path,
                "Lock asset identity is duplicated.",
            )
        )
    else:
        added_asset_id = asset_id.casefold()

    original = _safe_repo_relative(path_value)
    if original is None:
        row_findings.append(
            _containment_finding(
                "unsafe-original-path",
                str(path_value),
                "Original source path is not normalized and repository-relative.",
            )
        )
        retained_ok = containment_ok = preserved_ok = post_state_ok = False
        return _row()
    original_key = original.as_posix().casefold()
    if original_key in seen_paths:
        row_findings.append(
            _containment_finding(
                "duplicate-lock-path",
                original.as_posix(),
                "Lock source path is duplicated.",
            )
        )
        retained_ok = containment_ok = preserved_ok = post_state_ok = False
        return _row()
    added_path_key = original_key
    added_path_spelling = original.as_posix()

    path = original.as_posix()
    policy = _policy_contract(path, consumer_policy_paths)
    if policy is None:
        row_findings.append(
            _containment_finding(
                "lock-source-outside-policy",
                path,
                "Lock source path has no independently derivable A00 policy class.",
            )
        )
        retained_ok = external_local_ok = containment_ok = False
        preserved_ok = post_state_ok = False
        return _row()

    expected_disposition = policy["disposition"]
    expected_hash_mode = policy["content_hash_mode"]
    expected_containment_value = policy["containment_target"]
    expected_preserved_value = policy["preserved_original_target"]
    expected_post_state_rule = policy["post_state_rule"]
    expected_post_state_hash_mode = policy["post_state_hash_mode"]

    if (
        type(entry.get("bytes")) is not int
        or entry["bytes"] < 0
        or not isinstance(entry.get("sha256"), str)
        or re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) is None
    ):
        row_findings.append(
            _containment_finding(
                "invalid-lock-asset-metadata",
                path,
                "Locked byte length or SHA-256 is invalid.",
            )
        )
        retained_ok = external_local_ok = containment_ok = False
        preserved_ok = post_state_ok = False
        return _row()

    policy_row_ok = True
    if entry.get("disposition") != expected_disposition:
        row_findings.append(
            _containment_finding(
                "lock-policy-disposition-mismatch",
                path,
                "Lock disposition differs from the independently recomputed A00 policy.",
            )
        )
        policy_row_ok = False
    if "content_hash_mode" not in entry:
        row_findings.append(
            _containment_finding(
                "missing-content-hash-mode",
                path,
                "Current-schema asset row must declare content_hash_mode.",
            )
        )
        policy_row_ok = False
    elif entry.get("content_hash_mode") != expected_hash_mode:
        row_findings.append(
            _containment_finding(
                "lock-policy-content-hash-mode-mismatch",
                path,
                "Lock content hash mode differs from the independently recomputed A00 policy.",
            )
        )
        policy_row_ok = False

    containment_value = entry.get("containment_target")
    preserved_value = entry.get("preserved_original_target")
    if containment_value != expected_containment_value:
        row_findings.append(
            _containment_finding(
                "lock-policy-containment-target-mismatch",
                path,
                "Lock containment target differs from the deterministic A00 target.",
            )
        )
        policy_row_ok = False
    if preserved_value != expected_preserved_value:
        row_findings.append(
            _containment_finding(
                "lock-policy-preserved-original-target-mismatch",
                path,
                "Lock preserved-original target differs from the deterministic A00 target.",
            )
        )
        policy_row_ok = False
    if containment_value is not None and preserved_value is not None:
        row_findings.append(
            _containment_finding(
                "ambiguous-post-state",
                path,
                "Asset cannot declare both containment and preserved-original targets.",
            )
        )
        policy_row_ok = False

    post_state_fields = (
        "post_state_rule",
        "post_state_hash_mode",
        "expected_post_sha256",
        "expected_post_bytes",
    )
    if expected_preserved_value is not None:
        if entry.get("post_state_rule") != expected_post_state_rule:
            row_findings.append(
                _containment_finding(
                    "lock-policy-post-state-rule-mismatch",
                    path,
                    "Preserved row post-state rule differs from the exact A00 rule.",
                )
            )
            policy_row_ok = False
        if "post_state_hash_mode" not in entry:
            row_findings.append(
                _containment_finding(
                    "missing-post-state-hash-mode",
                    path,
                    "Current-schema preserved row must declare post_state_hash_mode.",
                )
            )
            policy_row_ok = False
        elif entry.get("post_state_hash_mode") != expected_post_state_hash_mode:
            row_findings.append(
                _containment_finding(
                    "lock-policy-post-state-hash-mode-mismatch",
                    path,
                    "Preserved row post-state hash mode differs from the A00 policy.",
                )
            )
            policy_row_ok = False
    elif any(field in entry for field in post_state_fields):
        row_findings.append(
            _containment_finding(
                "unexpected-post-state-metadata",
                path,
                "Only an exact policy-declared preserved row may carry post-state metadata.",
            )
        )
        policy_row_ok = False

    if not policy_row_ok:
        if expected_containment_value is not None:
            containment_ok = False
        elif expected_preserved_value is not None:
            preserved_ok = post_state_ok = False
        elif expected_disposition == "ExternalLocal":
            external_local_ok = False
        else:
            retained_ok = False

    if expected_containment_value is not None:
        containment_assets += 1
        target = _safe_repo_relative(expected_containment_value)
        if target is None:
            row_findings.append(
                _containment_finding(
                    "invalid-policy-containment-target",
                    path,
                    "Recomputed A00 containment target is not repository-relative.",
                )
            )
            containment_ok = False
            return _row()
        target_key = target.as_posix().casefold()
        if target_key in seen_targets:
            row_findings.append(
                _containment_finding(
                    "duplicate-containment-target",
                    target.as_posix(),
                    "Multiple source assets map to the same deterministic target.",
                )
            )
            containment_ok = False
            return _row()
        added_target_key = target_key
        added_target_spelling = target.as_posix()
        if os.path.lexists(root / Path(*original.parts)):
            row_findings.append(
                _containment_finding(
                    "original-source-still-present",
                    path,
                    "Contained source still exists at its original provider path.",
                )
            )
            containment_ok = False
        target_valid, target_findings = _verify_locked_file(
            root,
            target,
            expected_bytes=entry["bytes"],
            expected_sha256=entry["sha256"],
            role="containment",
            hash_mode=expected_hash_mode,
        )
        row_findings.extend(target_findings)
        if not target_valid:
            containment_ok = False
        if target_valid and not os.path.lexists(root / Path(*original.parts)):
            verified_targets += 1
        return _row()

    if expected_preserved_value is not None:
        preserved_original_assets += 1
        preserved = _safe_repo_relative(expected_preserved_value)
        if preserved is None:
            row_findings.append(
                _containment_finding(
                    "invalid-policy-preserved-original-target",
                    path,
                    "Recomputed A00 preserved-original target is not repository-relative.",
                )
            )
            preserved_ok = post_state_ok = False
            return _row()
        target_key = preserved.as_posix().casefold()
        if target_key in seen_targets:
            row_findings.append(
                _containment_finding(
                    "duplicate-containment-target",
                    preserved.as_posix(),
                    "Multiple source assets map to the same deterministic target.",
                )
            )
            preserved_ok = False
            return _row()
        added_target_key = target_key
        added_target_spelling = preserved.as_posix()
        target_valid, target_findings = _verify_locked_file(
            root,
            preserved,
            expected_bytes=entry["bytes"],
            expected_sha256=entry["sha256"],
            role="containment",
            hash_mode=expected_hash_mode,
        )
        row_findings.extend(target_findings)
        if target_valid:
            verified_targets += 1
        else:
            preserved_ok = post_state_ok = False
            return _row()

        try:
            preserved_data = (root / Path(*preserved.parts)).read_bytes()
            narrowed_data = narrow_claude_md(preserved_data)
            policy_post_data = _hash_material(
                narrowed_data, expected_post_state_hash_mode
            )
        except (OSError, ValueError):
            row_findings.append(
                _containment_finding(
                    "policy-post-state-recompute-failed",
                    path,
                    "Deterministic live post-state could not be recomputed from the preserved original.",
                )
            )
            post_state_ok = False
            return _row()

        policy_post_bytes = len(policy_post_data)
        policy_post_sha256 = hashlib.sha256(policy_post_data).hexdigest()
        if (
            entry.get("expected_post_bytes") != policy_post_bytes
            or entry.get("expected_post_sha256") != policy_post_sha256
        ):
            row_findings.append(
                _containment_finding(
                    "lock-policy-post-state-receipt-mismatch",
                    path,
                    "Lock post-state receipt differs from deterministic narrowing of the preserved original.",
                )
            )
            post_state_ok = False

        live_valid, live_findings = _verify_locked_file(
            root,
            original,
            expected_bytes=policy_post_bytes,
            expected_sha256=policy_post_sha256,
            role="post_state",
            hash_mode=expected_post_state_hash_mode,
        )
        row_findings.extend(live_findings)
        if live_valid:
            verified_post_state_sources += 1
        else:
            post_state_ok = False
        return _row()

    if expected_disposition == "ExternalLocal":
        external_local_assets += 1
        original_path = root / Path(*original.parts)
        if not os.path.lexists(original_path):
            return _row()
        present_external_local_sources += 1
        external_valid, external_findings = _verify_locked_file(
            root,
            original,
            expected_bytes=entry["bytes"],
            expected_sha256=entry["sha256"],
            role="external_local",
            hash_mode=expected_hash_mode,
        )
        row_findings.extend(external_findings)
        if not external_valid:
            external_local_ok = False
        return _row()

    retained_assets += 1
    if expected_disposition in {"Quarantine", "Archive", "Supersede"}:
        row_findings.append(
            _containment_finding(
                "incomplete-policy-storage-contract",
                path,
                "Recomputed contained or superseded policy lacks its deterministic target.",
            )
        )
        retained_ok = containment_ok = preserved_ok = post_state_ok = False
        return _row()
    retained_valid, retained_findings = _verify_locked_file(
        root,
        original,
        expected_bytes=entry["bytes"],
        expected_sha256=entry["sha256"],
        role="retained",
        hash_mode=expected_hash_mode,
    )
    row_findings.extend(retained_findings)
    if retained_valid:
        verified_retained_sources += 1
    else:
        retained_ok = False
    return _row()


def verify_containment(root: Path, out_dir: Path) -> dict[str, Any]:
    """Verify every locked source and the empty live provider surfaces without writes."""
    root = root.resolve()
    resolved_out_dir = out_dir.resolve()
    lock_path = resolved_out_dir / "source-assets.lock.json"
    findings: list[dict[str, str]] = []
    checks = {
        "lock_structure": "FAIL",
        "manifest_hash": "FAIL",
        "policy_binding": "FAIL",
        "output_bindings": "FAIL",
        "inventory_lock_membership": "FAIL",
        "prior_lock_binding": "FAIL",
        "asset_post_states": "FAIL",
        "retained_sources": "FAIL",
        "external_local_sources": "FAIL",
        "containment_targets": "FAIL",
        "preserved_originals": "FAIL",
        "post_state_sources": "FAIL",
        "containment_root_membership": "FAIL",
        "live_surfaces": "FAIL",
    }
    if lock_path.is_symlink():
        findings.append(
            _containment_finding(
                "unsafe-lock-symlink",
                "source-assets.lock.json",
                "Containment source lock must not be a symlink.",
            )
        )
        return _failed_containment_receipt(findings, checks)
    try:
        parsed = json.loads(lock_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        findings.append(
            _containment_finding(
                "lock-unreadable",
                "source-assets.lock.json",
                "Containment source lock is absent or not valid UTF-8 JSON.",
            )
        )
        return _failed_containment_receipt(findings, checks)
    if not isinstance(parsed, dict):
        findings.append(
            _containment_finding(
                "invalid-lock-structure",
                "source-assets.lock.json",
                "Source lock must be a JSON object.",
            )
        )
        return _failed_containment_receipt(findings, checks)
    raw_entries = parsed.get("assets")
    if not isinstance(raw_entries, list):
        findings.append(
            _containment_finding(
                "invalid-lock-structure",
                "source-assets.lock.json",
                "Source lock must contain an assets array.",
            )
        )
        return _failed_containment_receipt(findings, checks)

    entries = [entry for entry in raw_entries if isinstance(entry, dict)]
    if len(entries) != len(raw_entries):
        findings.append(
            _containment_finding(
                "invalid-lock-entry",
                "source-assets.lock.json",
                "Every source lock asset must be an object.",
            )
        )
    if (
        parsed.get("schema_version") != SCHEMA_VERSION
        or parsed.get("phase") != "A00"
        or parsed.get("authority_claim") != "None"
    ):
        findings.append(
            _containment_finding(
                "invalid-lock-envelope",
                "source-assets.lock.json",
                "Source lock envelope does not match the A00 no-authority schema.",
            )
        )

    recomputed_manifest = _lock_manifest_sha256(entries)
    if parsed.get("source_assets_sha256") == recomputed_manifest:
        checks["manifest_hash"] = "PASS"
    else:
        findings.append(
            _containment_finding(
                "lock-manifest-mismatch",
                "source-assets.lock.json",
                "Source asset manifest hash does not match the lock entries.",
            )
        )
    if parsed.get("asset_count") != len(entries):
        findings.append(
            _containment_finding(
                "lock-asset-count-mismatch",
                "source-assets.lock.json",
                "Declared asset count does not match the lock entries.",
            )
        )
    if parsed.get("policy_sha256") == _policy_sha256():
        checks["policy_binding"] = "PASS"
    else:
        findings.append(
            _containment_finding(
                "lock-policy-mismatch",
                "source-assets.lock.json",
                "Source lock is not bound to the active A00 policy.",
            )
        )

    output_findings = _verify_output_bindings(parsed, resolved_out_dir)
    findings.extend(output_findings)
    if not output_findings:
        checks["output_bindings"] = "PASS"

    inventory_membership_findings = _verify_inventory_lock_membership(
        resolved_out_dir, parsed, entries
    )
    findings.extend(inventory_membership_findings)
    if not inventory_membership_findings:
        checks["inventory_lock_membership"] = "PASS"

    prior_lock_findings = _verify_prior_lock_binding(root, parsed, entries)
    findings.extend(prior_lock_findings)
    if not prior_lock_findings:
        checks["prior_lock_binding"] = "PASS"

    seen_asset_ids: set[str] = set()
    seen_paths: set[str] = set()
    locked_path_spellings: set[str] = set()
    seen_targets: set[str] = set()
    expected_target_spellings: set[str] = set()
    retained_assets = 0
    external_local_assets = 0
    present_external_local_sources = 0
    containment_assets = 0
    preserved_original_assets = 0
    verified_retained_sources = 0
    verified_targets = 0
    verified_post_state_sources = 0
    retained_ok = True
    external_local_ok = True
    containment_ok = True
    preserved_ok = True
    post_state_ok = True
    asset_findings_start = len(findings)
    consumer_policy_paths = _filesystem_consumer_paths(root, entries)

    for entry in entries:
        row = _check_containment_asset_row(
            entry,
            root,
            consumer_policy_paths,
            seen_asset_ids,
            seen_paths,
            seen_targets,
        )
        findings.extend(row.findings)
        for flag in row.failed_flags:
            if flag == "retained_ok":
                retained_ok = False
            elif flag == "external_local_ok":
                external_local_ok = False
            elif flag == "containment_ok":
                containment_ok = False
            elif flag == "preserved_ok":
                preserved_ok = False
            elif flag == "post_state_ok":
                post_state_ok = False
        retained_assets += row.retained_assets
        external_local_assets += row.external_local_assets
        present_external_local_sources += row.present_external_local_sources
        containment_assets += row.containment_assets
        preserved_original_assets += row.preserved_original_assets
        verified_retained_sources += row.verified_retained_sources
        verified_targets += row.verified_targets
        verified_post_state_sources += row.verified_post_state_sources
        if row.added_asset_id is not None:
            seen_asset_ids.add(row.added_asset_id)
        if row.added_path_key is not None:
            seen_paths.add(row.added_path_key)
            locked_path_spellings.add(row.added_path_spelling)
        if row.added_target_key is not None:
            seen_targets.add(row.added_target_key)
            expected_target_spellings.add(row.added_target_spelling)
    containment_root_findings = _verify_containment_root_membership(
        root, expected_target_spellings
    )
    findings.extend(containment_root_findings)
    if containment_root_findings:
        containment_ok = preserved_ok = False
    else:
        checks["containment_root_membership"] = "PASS"
    structural_codes = {
        "invalid-lock-entry",
        "invalid-lock-envelope",
        "lock-asset-count-mismatch",
        "invalid-lock-asset-id",
        "duplicate-lock-asset-id",
        "unsafe-original-path",
        "duplicate-lock-path",
        "invalid-lock-asset-metadata",
        "lock-source-outside-policy",
        "lock-policy-disposition-mismatch",
        "missing-content-hash-mode",
        "lock-policy-content-hash-mode-mismatch",
        "lock-policy-containment-target-mismatch",
        "lock-policy-preserved-original-target-mismatch",
        "ambiguous-post-state",
        "lock-policy-post-state-rule-mismatch",
        "missing-post-state-hash-mode",
        "lock-policy-post-state-hash-mode-mismatch",
        "lock-policy-post-state-receipt-mismatch",
        "unexpected-post-state-metadata",
        "incomplete-policy-storage-contract",
    }
    policy_codes = {
        code
        for code in structural_codes
        if code.startswith("lock-policy-")
        or code.startswith("missing-")
        or code in {"lock-source-outside-policy", "incomplete-policy-storage-contract"}
    }
    if any(item["code"] in policy_codes for item in findings):
        checks["policy_binding"] = "FAIL"
    if not any(item["code"] in structural_codes for item in findings):
        checks["lock_structure"] = "PASS"
    if len(findings) == asset_findings_start:
        checks["asset_post_states"] = "PASS"
    if retained_ok:
        checks["retained_sources"] = "PASS"
    if external_local_ok:
        checks["external_local_sources"] = "PASS"

    if containment_ok:
        checks["containment_targets"] = "PASS"
    if preserved_ok:
        checks["preserved_originals"] = "PASS"
    if post_state_ok:
        checks["post_state_sources"] = "PASS"

    live_findings = _verify_live_surfaces(root, resolved_out_dir, locked_path_spellings)
    findings.extend(live_findings)
    if not live_findings:
        checks["live_surfaces"] = "PASS"
    findings = sorted(
        findings, key=lambda item: (item["path"], item["code"], item["message"])
    )
    return {
        "schema_version": SCHEMA_VERSION,
        "phase": "A00",
        "receipt_type": "A00ContainmentVerification",
        "authority_claim": "None",
        "status": "PASS" if not findings else "FAIL",
        "policy_sha256": _policy_sha256(),
        "source_assets_sha256": parsed.get("source_assets_sha256"),
        "checks": checks,
        "counts": {
            "lock_assets": len(entries),
            "retained_assets": retained_assets,
            "external_local_assets": external_local_assets,
            "present_external_local_sources": present_external_local_sources,
            "containment_assets": containment_assets,
            "preserved_original_assets": preserved_original_assets,
            "verified_retained_sources": verified_retained_sources,
            "verified_targets": verified_targets,
            "verified_post_state_sources": verified_post_state_sources,
            "findings": len(findings),
        },
        "findings": findings,
    }
