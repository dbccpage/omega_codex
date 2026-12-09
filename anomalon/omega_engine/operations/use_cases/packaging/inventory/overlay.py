"""Prior containment lock validation and logical source overlay reconstruction."""

from __future__ import annotations

import hashlib
import json
import os
import re
import stat
from pathlib import Path, PurePosixPath
from typing import Any

from anomalon.omega_engine.operations.domain.packaging.inventory_models import (
    CANONICAL_LF_HASH_MODE,
    CONTENT_HASH_MODES,
    SCHEMA_VERSION,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.classifier import (
    _classify,
    _policy_contract,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.git_utils import (
    _canonical_text_bytes,
    _hash_material,
    _is_excluded,
    _is_text_path,
    _line_count,
    _relative_if_inside,
    _stable_id,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.validator import (
    _lock_manifest_sha256,
    _overlay_error,
)


def _safe_repo_relative(value: object) -> PurePosixPath | None:
    if not isinstance(value, str) or not value or "\\" in value:
        return None
    path = PurePosixPath(value)
    if path.is_absolute() or path.as_posix() != value:
        return None
    if any(part in {"", ".", ".."} for part in path.parts):
        return None
    if path.parts and re.match(r"^[A-Za-z]:", path.parts[0]):
        return None
    return path


def _has_symlink_component(root: Path, relative: PurePosixPath) -> bool:
    current = root
    for part in relative.parts:
        current /= part
        if current.is_symlink():
            return True
        try:
            attributes = getattr(os.lstat(current), "st_file_attributes", 0)
        except OSError:
            continue
        if attributes & getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0x400):
            return True
    return False


def _reference_labels(data: bytes, spine_assets: list[dict[str, Any]]) -> list[str]:
    from anomalon.omega_engine.operations.domain.packaging.inventory_models import GENERIC_CONSUMER_TOKENS

    labels = {
        label
        for label, tokens in GENERIC_CONSUMER_TOKENS.items()
        if any(token in data for token in tokens)
    }
    for spine in spine_assets:
        filename = PurePosixPath(spine["path"]).name.encode("utf-8")
        full_path = spine["path"].encode("utf-8")
        if filename in data or full_path in data:
            labels.add(f"spine:{spine['asset_id']}")
    return sorted(labels)


def _spine_assets_from_lock_entries(entries: list[dict[str, Any]]) -> list[dict[str, Any]]:
    spine_assets: list[dict[str, Any]] = []
    for entry in entries:
        path = entry.get("path")
        if not isinstance(path, str):
            continue
        classification = _classify(path)
        if classification is None or classification["surface"] != "spine":
            continue
        asset_id = entry.get("asset_id")
        spine_assets.append(
            {
                "path": path,
                "asset_id": (
                    asset_id
                    if isinstance(asset_id, str)
                    else _stable_id("asset", path.casefold())
                ),
            }
        )
    return spine_assets


def _consumer_entry_skipped(path: object) -> bool:
    return (
        not isinstance(path, str)
        or _classify(path) is not None
        or not _is_text_path(path)
        or _is_excluded(path)
    )


def _referenced_consumer_path(
    root: Path, entry: dict[str, Any], spine_assets: list[dict[str, Any]]
) -> str | None:
    path = entry.get("path")
    if _consumer_entry_skipped(path):
        return None
    relative = _safe_repo_relative(path)
    if relative is None or _has_symlink_component(root, relative):
        return None
    target = root / Path(*relative.parts)
    if not target.is_file():
        return None
    try:
        data = target.read_bytes()
    except OSError:
        return None
    if b"\0" in data or not _reference_labels(data, spine_assets):
        return None
    return relative.as_posix()


def _filesystem_consumer_paths(root: Path, entries: list[dict[str, Any]]) -> set[str]:
    """Re-derive present repository consumers without consulting Git metadata."""
    spine_assets = _spine_assets_from_lock_entries(entries)
    consumers: set[str] = set()
    for entry in entries:
        relative = _referenced_consumer_path(root, entry, spine_assets)
        if relative is not None:
            consumers.add(relative)
    return consumers


def _prior_lock_candidate(root: Path, prior_lock_path: Path) -> Path:
    if prior_lock_path.is_absolute():
        return prior_lock_path
    return root / prior_lock_path


def _read_prior_lock_document(
    candidate: Path, prior_lock_path: Path, errors: list[dict[str, Any]]
) -> tuple[bytes, Any] | None:
    try:
        lock_bytes = candidate.read_bytes()
        parsed = json.loads(lock_bytes.decode("utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        errors.append(
            _overlay_error(
                "prior-lock-unreadable",
                str(prior_lock_path).replace("\\", "/"),
                "Prior containment lock is not readable UTF-8 JSON.",
            )
        )
        return None
    return lock_bytes, parsed


def _prior_lock_mapping(parsed: Any, errors: list[dict[str, Any]]) -> dict[str, Any] | None:
    if isinstance(parsed, dict):
        return parsed
    errors.append(
        _overlay_error(
            "prior-lock-invalid-schema",
            "source-assets.lock.json",
            "Prior containment lock must be a JSON object.",
        )
    )
    return None


def _prior_lock_asset_rows(parsed: dict[str, Any], errors: list[dict[str, Any]]) -> list[Any] | None:
    entries_value = parsed.get("assets")
    if isinstance(entries_value, list):
        return entries_value
    errors.append(
        _overlay_error(
            "prior-lock-invalid-schema",
            "source-assets.lock.json",
            "Prior containment lock must contain an assets array.",
        )
    )
    return None


def _legacy_no_authority(parsed: dict[str, Any]) -> bool:
    return parsed.get("authority_claim") == "None" or (
        "authority_claim" not in parsed and parsed.get("authority_effect") == "None"
    )


def _append_prior_lock_shape_errors(
    parsed: dict[str, Any], entries_value: list[Any], errors: list[dict[str, Any]]
) -> list[dict[str, Any]]:
    entries = [entry for entry in entries_value if isinstance(entry, dict)]
    legacy_no_authority = _legacy_no_authority(parsed)
    if (
        parsed.get("schema_version") != SCHEMA_VERSION
        or parsed.get("phase") != "A00"
        or not legacy_no_authority
        or len(entries) != len(entries_value)
    ):
        errors.append(
            _overlay_error(
                "prior-lock-invalid-schema",
                "source-assets.lock.json",
                "Prior lock schema, phase, no-authority envelope, or asset rows are invalid.",
            )
        )
    if parsed.get("asset_count") != len(entries):
        errors.append(
            _overlay_error(
                "prior-lock-asset-count-mismatch",
                "source-assets.lock.json",
                "Prior lock asset_count does not match its asset rows.",
            )
        )
    if parsed.get("source_assets_sha256") != _lock_manifest_sha256(entries):
        errors.append(
            _overlay_error(
                "prior-lock-manifest-mismatch",
                "source-assets.lock.json",
                "Prior lock source asset manifest hash is invalid.",
            )
        )
    return entries


def _append_content_hash_mode_errors(
    entry: dict[str, Any], path: str, policy: dict[str, Any], errors: list[dict[str, Any]]
) -> None:
    if "content_hash_mode" not in entry:
        errors.append(
            _overlay_error(
                "prior-lock-missing-content-hash-mode",
                path,
                "Current-schema asset rows must declare content_hash_mode.",
            )
        )
        return
    if entry.get("content_hash_mode") not in CONTENT_HASH_MODES:
        errors.append(
            _overlay_error(
                "prior-lock-invalid-content-hash-mode",
                path,
                "Prior lock content_hash_mode is outside the closed vocabulary.",
            )
        )
        return
    if entry.get("content_hash_mode") != policy["content_hash_mode"]:
        errors.append(
            _overlay_error(
                "prior-lock-policy-content-hash-mode-mismatch",
                path,
                "Prior lock content hash mode differs from independently recomputed policy.",
            )
        )


def _append_preserved_post_state_errors(
    entry: dict[str, Any], path: str, policy: dict[str, Any], errors: list[dict[str, Any]]
) -> None:
    if entry.get("post_state_rule") != policy["post_state_rule"]:
        errors.append(
            _overlay_error(
                "prior-lock-policy-post-state-rule-mismatch",
                path,
                "Prior lock post-state rule differs from deterministic policy.",
            )
        )
    if "post_state_hash_mode" not in entry:
        errors.append(
            _overlay_error(
                "prior-lock-missing-post-state-hash-mode",
                path,
                "Current-schema preserved rows must declare post_state_hash_mode.",
            )
        )
        return
    if entry.get("post_state_hash_mode") != policy["post_state_hash_mode"]:
        errors.append(
            _overlay_error(
                "prior-lock-policy-post-state-hash-mode-mismatch",
                path,
                "Prior lock post-state hash mode differs from deterministic policy.",
            )
        )


def _append_post_state_policy_errors(
    entry: dict[str, Any], path: str, policy: dict[str, Any], errors: list[dict[str, Any]]
) -> None:
    if policy["preserved_original_target"] is not None:
        _append_preserved_post_state_errors(entry, path, policy, errors)
        return
    unexpected = (
        "post_state_rule",
        "post_state_hash_mode",
        "expected_post_sha256",
        "expected_post_bytes",
    )
    if any(field in entry for field in unexpected):
        errors.append(
            _overlay_error(
                "prior-lock-unexpected-post-state-metadata",
                path,
                "Only the policy-declared preserved row may carry post-state metadata.",
            )
        )


def _append_prior_entry_policy_errors(
    root: Path, entries: list[dict[str, Any]], errors: list[dict[str, Any]]
) -> None:
    consumer_policy_paths = _filesystem_consumer_paths(root, entries)
    for entry in entries:
        path_value = entry.get("path")
        rendered_path = path_value if isinstance(path_value, str) else "source-assets.lock.json"
        original = _safe_repo_relative(path_value)
        if original is None:
            errors.append(
                _overlay_error(
                    "prior-lock-unsafe-original-path",
                    rendered_path,
                    "Prior lock source path is not normalized and repository-relative.",
                )
            )
            continue
        policy = _policy_contract(original.as_posix(), consumer_policy_paths)
        if policy is None:
            errors.append(
                _overlay_error(
                    "prior-lock-source-outside-policy",
                    original.as_posix(),
                    "Prior lock source has no independently derivable A00 policy class.",
                )
            )
            continue
        if entry.get("disposition") != policy["disposition"]:
            errors.append(
                _overlay_error(
                    "prior-lock-policy-disposition-mismatch",
                    original.as_posix(),
                    "Prior lock disposition differs from independently recomputed policy.",
                )
            )
        _append_content_hash_mode_errors(entry, original.as_posix(), policy, errors)
        if entry.get("containment_target") != policy["containment_target"]:
            errors.append(
                _overlay_error(
                    "prior-lock-policy-containment-target-mismatch",
                    original.as_posix(),
                    "Prior lock containment target differs from the deterministic A00 target.",
                )
            )
        preserved = entry.get("preserved_original_target")
        if preserved != policy["preserved_original_target"]:
            errors.append(
                _overlay_error(
                    "prior-lock-policy-preserved-original-target-mismatch",
                    original.as_posix(),
                    "Prior lock preserved-original target differs from deterministic policy.",
                )
            )
        _append_post_state_policy_errors(entry, original.as_posix(), policy, errors)


def _note_prior_asset_id(
    entry: dict[str, Any], seen_asset_ids: set[str], errors: list[dict[str, Any]]
) -> None:
    asset_id = entry.get("asset_id")
    path_value = entry.get("path")
    if not isinstance(asset_id, str) or not asset_id:
        errors.append(
            _overlay_error(
                "prior-lock-invalid-asset-id",
                str(path_value),
                "Prior lock asset identity is missing or invalid.",
            )
        )
        return
    if asset_id.casefold() in seen_asset_ids:
        errors.append(
            _overlay_error(
                "prior-lock-duplicate-asset-id",
                str(path_value),
                "Prior lock asset identity is duplicated.",
            )
        )
        return
    seen_asset_ids.add(asset_id.casefold())


def _is_sha256_text(value: object) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def _external_lines_metadata_ok(path: str, expected_lines: object) -> bool:
    if _is_text_path(path):
        return type(expected_lines) is int and expected_lines >= 0
    return expected_lines is None


def _external_receipt_metadata_ok(entry: dict[str, Any], original: PurePosixPath) -> bool:
    expected_bytes = entry.get("bytes")
    return (
        isinstance(entry.get("tracked"), bool)
        and isinstance(entry.get("ignored"), bool)
        and type(expected_bytes) is int
        and expected_bytes >= 0
        and _is_sha256_text(entry.get("sha256"))
        and _is_sha256_text(entry.get("semantic_sha256"))
        and _external_lines_metadata_ok(original.as_posix(), entry.get("lines"))
    )


def _claim_logical_original(
    path_value: object,
    seen_logical_paths: set[str],
    errors: list[dict[str, Any]],
    *,
    unsafe_code: str,
    unsafe_message: str,
    duplicate_message: str,
) -> PurePosixPath | None:
    original = _safe_repo_relative(path_value)
    if (
        original is None
        or original.as_posix().startswith(".agents/")
        or _is_excluded(original.as_posix())
    ):
        errors.append(_overlay_error(unsafe_code, str(path_value), unsafe_message))
        return None
    original_key = original.as_posix().casefold()
    if original_key in seen_logical_paths:
        errors.append(
            _overlay_error(
                "prior-lock-duplicate-logical-path",
                original.as_posix(),
                duplicate_message,
            )
        )
        return None
    seen_logical_paths.add(original_key)
    return original


def _external_receipt_bytes_differ(
    data: bytes, receipt_data: bytes, entry: dict[str, Any], original: PurePosixPath
) -> bool:
    if len(receipt_data) != entry.get("bytes"):
        return True
    if hashlib.sha256(receipt_data).hexdigest() != entry.get("sha256"):
        return True
    semantic = hashlib.sha256(_canonical_text_bytes(data)).hexdigest()
    if semantic != entry.get("semantic_sha256"):
        return True
    expected_lines = _line_count(data) if _is_text_path(original.as_posix()) else None
    return expected_lines != entry.get("lines")


def _external_local_bytes_match(
    data: bytes,
    entry: dict[str, Any],
    original: PurePosixPath,
    receipt_metadata_valid: bool,
    errors: list[dict[str, Any]],
) -> bool:
    receipt_data = _hash_material(data, str(entry.get("content_hash_mode")))
    if not receipt_metadata_valid:
        return True
    if not _external_receipt_bytes_differ(data, receipt_data, entry, original):
        return True
    errors.append(
        _overlay_error(
            "overlay-external-local-receipt-mismatch",
            original.as_posix(),
            "Present ExternalLocal bytes differ from the bound prior observation.",
        )
    )
    return False


def _external_local_present_matches(
    root: Path,
    original: PurePosixPath,
    entry: dict[str, Any],
    receipt_metadata_valid: bool,
    errors: list[dict[str, Any]],
) -> bool:
    original_path = root / Path(*original.parts)
    if _has_symlink_component(root, original):
        errors.append(
            _overlay_error(
                "overlay-external-local-reparse",
                original.as_posix(),
                "ExternalLocal source or one of its components is a symlink or reparse point.",
            )
        )
        return False
    if not os.path.lexists(original_path):
        return True
    if not original_path.is_file():
        errors.append(
            _overlay_error(
                "overlay-external-local-not-file",
                original.as_posix(),
                "Present ExternalLocal source is not a regular file.",
            )
        )
        return False
    try:
        data = original_path.read_bytes()
    except OSError:
        errors.append(
            _overlay_error(
                "overlay-external-local-unreadable",
                original.as_posix(),
                "Present ExternalLocal source cannot be read.",
            )
        )
        return False
    return _external_local_bytes_match(data, entry, original, receipt_metadata_valid, errors)


def _overlay_external_local(
    root: Path,
    entry: dict[str, Any],
    overlay: dict[str, dict[str, Any]],
    seen_logical_paths: set[str],
    errors: list[dict[str, Any]],
) -> bool:
    has_storage = (
        entry.get("containment_target") is not None
        or entry.get("preserved_original_target") is not None
    )
    if has_storage:
        return False
    if entry.get("disposition") != "ExternalLocal":
        return True
    original = _claim_logical_original(
        entry.get("path"),
        seen_logical_paths,
        errors,
        unsafe_code="prior-lock-unsafe-external-local-path",
        unsafe_message="ExternalLocal prior observation is not a safe provider path.",
        duplicate_message="Multiple prior rows declare the same logical original path.",
    )
    if original is None:
        return True
    tracked = entry.get("tracked")
    ignored = entry.get("ignored")
    receipt_metadata_valid = _external_receipt_metadata_ok(entry, original)
    if not receipt_metadata_valid:
        errors.append(
            _overlay_error(
                "prior-lock-invalid-external-local-receipt",
                original.as_posix(),
                "ExternalLocal prior observation lacks exact hash/count metadata.",
            )
        )
    physical_valid = _external_local_present_matches(
        root, original, entry, receipt_metadata_valid, errors
    )
    if receipt_metadata_valid and physical_valid:
        overlay[original.as_posix()] = {
            "data": None,
            "tracked": tracked,
            "ignored": ignored,
            "observed_from": "prior-lock-observation",
            "physical_storage_path": original.as_posix(),
            "storage_field": None,
            "prior_disposition": "ExternalLocal",
            "prior_observation": entry,
        }
    return True


def _entry_targets_conflict(entry: dict[str, Any], errors: list[dict[str, Any]]) -> bool:
    has_containment = entry.get("containment_target") is not None
    has_preserved = entry.get("preserved_original_target") is not None
    if has_containment and has_preserved:
        errors.append(
            _overlay_error(
                "prior-lock-ambiguous-storage-target",
                str(entry.get("path")),
                "A logical source cannot declare both containment and preserved-original targets.",
            )
        )
        return True
    return False


def _preserved_target_ok(entry: dict[str, Any], target: PurePosixPath | None) -> bool:
    return (
        entry.get("disposition") == "Supersede"
        and target is not None
        and target.as_posix().startswith(".agents/quarantine/")
        and entry.get("post_state_rule") in {"NarrowedLiveSource", "SupersededLiveSource"}
    )


def _containment_prefix(disposition: object) -> str | None:
    if disposition == "Quarantine":
        return ".agents/quarantine/"
    if disposition == "Archive":
        return ".agents/archive/"
    return None


def _containment_target_ok(disposition: object, target: PurePosixPath | None) -> bool:
    prefix = _containment_prefix(disposition)
    return target is not None and prefix is not None and target.as_posix().startswith(prefix)


def _claim_storage_target(
    entry: dict[str, Any], seen_targets: set[str], errors: list[dict[str, Any]]
) -> tuple[PurePosixPath, str, object] | None:
    has_preserved = entry.get("preserved_original_target") is not None
    if has_preserved:
        target_value = entry.get("preserved_original_target")
        storage_field = "preserved_original_target"
        code = "prior-lock-unsafe-preserved-original-target"
        message = (
            "Preserved originals require Supersede, an explicit live post-state rule, "
            "and a target under .agents/quarantine/."
        )
        target = _safe_repo_relative(target_value)
        valid = _preserved_target_ok(entry, target)
    else:
        target_value = entry.get("containment_target")
        storage_field = "containment_target"
        code = "prior-lock-unsafe-containment-target"
        message = "Containment target is outside its disposition-bound quarantine/archive root."
        target = _safe_repo_relative(target_value)
        valid = _containment_target_ok(entry.get("disposition"), target)
    if not valid or target is None:
        errors.append(_overlay_error(code, str(target_value), message))
        return None
    target_key = target.as_posix().casefold()
    if target_key in seen_targets:
        errors.append(
            _overlay_error(
                "prior-lock-duplicate-containment-target",
                target.as_posix(),
                "Multiple logical sources map to the same physical containment file.",
            )
        )
        return None
    seen_targets.add(target_key)
    return target, storage_field, entry.get("disposition")


def _preserved_hash_matches(
    live_data: bytes, original: PurePosixPath, entry: dict[str, Any], errors: list[dict[str, Any]]
) -> bool:
    if entry.get("post_state_hash_mode") != CANONICAL_LF_HASH_MODE:
        errors.append(
            _overlay_error(
                "prior-lock-invalid-post-state-hash-mode",
                original.as_posix(),
                "Narrowed live post-state must use CanonicalLF hashing.",
            )
        )
        return False
    live_receipt_data = _hash_material(live_data, CANONICAL_LF_HASH_MODE)
    valid = True
    expected_post_bytes = entry.get("expected_post_bytes")
    if type(expected_post_bytes) is not int or expected_post_bytes != len(live_receipt_data):
        errors.append(
            _overlay_error(
                "overlay-post-state-length-mismatch",
                original.as_posix(),
                "CanonicalLF live post-state length differs from the prior lock.",
            )
        )
        valid = False
    expected_post_sha256 = entry.get("expected_post_sha256")
    digest = hashlib.sha256(live_receipt_data).hexdigest()
    hash_mismatch = (
        not isinstance(expected_post_sha256, str)
        or re.fullmatch(r"[0-9a-f]{64}", expected_post_sha256) is None
        or digest != expected_post_sha256
    )
    if hash_mismatch:
        errors.append(
            _overlay_error(
                "overlay-post-state-hash-mismatch",
                original.as_posix(),
                "CanonicalLF live post-state SHA-256 differs from the prior lock.",
            )
        )
        valid = False
    return valid


def _preserved_live_matches(
    root: Path, original: PurePosixPath, entry: dict[str, Any], errors: list[dict[str, Any]]
) -> bool:
    original_path = root / Path(*original.parts)
    if _has_symlink_component(root, original):
        errors.append(
            _overlay_error(
                "overlay-post-state-reparse",
                original.as_posix(),
                "Live post-state path or one of its components is a symlink or reparse point.",
            )
        )
        return False
    if not original_path.is_file():
        errors.append(
            _overlay_error(
                "overlay-post-state-missing",
                original.as_posix(),
                "Live post-state source is absent or not a regular file.",
            )
        )
        return False
    try:
        live_data = original_path.read_bytes()
    except OSError:
        errors.append(
            _overlay_error(
                "overlay-post-state-unreadable",
                original.as_posix(),
                "Live post-state source cannot be read.",
            )
        )
        return False
    return _preserved_hash_matches(live_data, original, entry, errors)


def _contained_post_state_valid(
    root: Path,
    original: PurePosixPath,
    entry: dict[str, Any],
    has_preserved: bool,
    errors: list[dict[str, Any]],
) -> bool:
    if has_preserved:
        return _preserved_live_matches(root, original, entry, errors)
    original_path = root / Path(*original.parts)
    if _has_symlink_component(root, original) or os.path.lexists(original_path):
        errors.append(
            _overlay_error(
                "overlay-original-collision",
                original.as_posix(),
                "Logical original path exists or traverses a symlink/reparse point; overlay is refused.",
            )
        )
        return False
    return True


def _read_overlay_target(
    root: Path, target: PurePosixPath, errors: list[dict[str, Any]]
) -> tuple[bytes | None, bool]:
    if _has_symlink_component(root, target):
        errors.append(
            _overlay_error(
                "overlay-target-reparse",
                target.as_posix(),
                "Containment target or one of its components is a symlink or reparse point.",
            )
        )
        return None, False
    target_path = root / Path(*target.parts)
    if not target_path.is_file():
        errors.append(
            _overlay_error(
                "overlay-target-missing",
                target.as_posix(),
                "Containment target is absent or not a regular file.",
            )
        )
        return None, False
    try:
        return target_path.read_bytes(), True
    except OSError:
        errors.append(
            _overlay_error(
                "overlay-target-unreadable",
                target.as_posix(),
                "Containment target cannot be read.",
            )
        )
        return None, False


def _overlay_target_bytes_match(
    data: bytes, entry: dict[str, Any], target: PurePosixPath, errors: list[dict[str, Any]]
) -> bool:
    valid = True
    expected_bytes = entry.get("bytes")
    if type(expected_bytes) is not int or expected_bytes != len(data):
        errors.append(
            _overlay_error(
                "overlay-target-length-mismatch",
                target.as_posix(),
                "Containment target byte length differs from the prior lock.",
            )
        )
        valid = False
    expected_sha256 = entry.get("sha256")
    hash_mismatch = (
        not isinstance(expected_sha256, str)
        or re.fullmatch(r"[0-9a-f]{64}", expected_sha256) is None
        or hashlib.sha256(data).hexdigest() != expected_sha256
    )
    if hash_mismatch:
        errors.append(
            _overlay_error(
                "overlay-target-hash-mismatch",
                target.as_posix(),
                "Containment target SHA-256 differs from the prior lock.",
            )
        )
        valid = False
    return valid


def _store_contained_overlay(
    overlay: dict[str, dict[str, Any]],
    original: PurePosixPath,
    target: PurePosixPath,
    data: bytes | None,
    *,
    tracked: object,
    ignored: object,
    storage_field: str,
    disposition: object,
    target_valid: bool,
    post_state_valid: bool,
    source_metadata_valid: bool,
) -> None:
    if not target_valid or not post_state_valid or not source_metadata_valid or data is None:
        return
    overlay[original.as_posix()] = {
        "data": data,
        "tracked": tracked,
        "ignored": ignored,
        "observed_from": "contained-source-overlay",
        "physical_storage_path": target.as_posix(),
        "storage_field": storage_field,
        "prior_disposition": disposition,
    }


def _overlay_contained(
    root: Path,
    entry: dict[str, Any],
    overlay: dict[str, dict[str, Any]],
    seen_logical_paths: set[str],
    seen_targets: set[str],
    errors: list[dict[str, Any]],
) -> None:
    has_preserved = entry.get("preserved_original_target") is not None
    original = _claim_logical_original(
        entry.get("path"),
        seen_logical_paths,
        errors,
        unsafe_code="prior-lock-unsafe-original-path",
        unsafe_message="Logical original path is not a safe agent-system source path.",
        duplicate_message="Multiple containment rows declare the same logical original path.",
    )
    if original is None:
        return
    claimed = _claim_storage_target(entry, seen_targets, errors)
    if claimed is None:
        return
    target, storage_field, disposition = claimed
    tracked = entry.get("tracked")
    ignored = entry.get("ignored")
    source_metadata_valid = isinstance(tracked, bool) and isinstance(ignored, bool)
    if not source_metadata_valid:
        errors.append(
            _overlay_error(
                "prior-lock-invalid-source-metadata",
                original.as_posix(),
                "Prior tracked/ignored source metadata must be boolean.",
            )
        )
    post_state_valid = _contained_post_state_valid(root, original, entry, has_preserved, errors)
    data, target_valid = _read_overlay_target(root, target, errors)
    if data is not None and not _overlay_target_bytes_match(data, entry, target, errors):
        target_valid = False
    _store_contained_overlay(
        overlay,
        original,
        target,
        data,
        tracked=tracked,
        ignored=ignored,
        storage_field=storage_field,
        disposition=disposition,
        target_valid=target_valid,
        post_state_valid=post_state_valid,
        source_metadata_valid=source_metadata_valid,
    )


def _build_prior_overlay(
    root: Path, entries: list[dict[str, Any]], errors: list[dict[str, Any]]
) -> dict[str, dict[str, Any]]:
    overlay: dict[str, dict[str, Any]] = {}
    seen_asset_ids: set[str] = set()
    seen_logical_paths: set[str] = set()
    seen_targets: set[str] = set()
    for entry in entries:
        _note_prior_asset_id(entry, seen_asset_ids, errors)
        if _overlay_external_local(root, entry, overlay, seen_logical_paths, errors):
            continue
        if _entry_targets_conflict(entry, errors):
            continue
        _overlay_contained(root, entry, overlay, seen_logical_paths, seen_targets, errors)
    return overlay


def _sorted_overlay_errors(errors: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return sorted(errors, key=lambda item: (item["path"], item["code"], item["message"]))


def _load_prior_containment_overlay(
    root: Path, prior_lock_path: Path
) -> tuple[dict[str, dict[str, Any]], dict[str, Any], list[dict[str, Any]]]:
    """Validate contained evidence and return an in-memory logical-source overlay."""
    candidate = _prior_lock_candidate(root, prior_lock_path)
    provenance: dict[str, Any] = {
        "mode": "contained-source-overlay",
        "prior_containment_lock_path": None,
        "prior_containment_lock_sha256": None,
        "prior_source_assets_sha256": None,
        "overlay_asset_count": 0,
    }
    errors: list[dict[str, Any]] = []
    candidate_relative = _relative_if_inside(root, candidate)
    if candidate_relative is None:
        errors.append(
            _overlay_error(
                "prior-lock-outside-repository",
                str(prior_lock_path).replace("\\", "/"),
                "Prior containment lock must have a deterministic repository-relative path.",
            )
        )
        return {}, provenance, errors
    provenance["prior_containment_lock_path"] = candidate_relative
    if candidate.is_symlink() or not candidate.is_file():
        errors.append(
            _overlay_error(
                "prior-lock-missing-or-unsafe",
                str(prior_lock_path).replace("\\", "/"),
                "Prior containment lock is absent, not a regular file, or a symlink.",
            )
        )
        return {}, provenance, errors
    loaded = _read_prior_lock_document(candidate, prior_lock_path, errors)
    if loaded is None:
        return {}, provenance, errors
    lock_bytes, parsed = loaded
    provenance["prior_containment_lock_sha256"] = hashlib.sha256(lock_bytes).hexdigest()
    parsed_object = _prior_lock_mapping(parsed, errors)
    if parsed_object is None:
        return {}, provenance, errors
    provenance["prior_source_assets_sha256"] = parsed_object.get("source_assets_sha256")
    entries_value = _prior_lock_asset_rows(parsed_object, errors)
    if entries_value is None:
        return {}, provenance, errors
    entries = _append_prior_lock_shape_errors(parsed_object, entries_value, errors)
    _append_prior_entry_policy_errors(root, entries, errors)
    if errors:
        return {}, provenance, errors
    overlay = _build_prior_overlay(root, entries, errors)
    if errors:
        return {}, provenance, _sorted_overlay_errors(errors)
    provenance["overlay_asset_count"] = sum(
        record["storage_field"] is not None for record in overlay.values()
    )
    return overlay, provenance, []
