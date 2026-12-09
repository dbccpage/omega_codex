"""Output bindings, prior-lock binding, and containment-file checks."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
from typing import Any

from anomalon.omega_engine.operations.domain.packaging.inventory_models import (
    CONTAINMENT_ROOT_METADATA,
    EXACT_RAW_HASH_MODE,
    LOCK_SELF_VERIFICATION_NOTE,
    OUTPUT_NAMES,
    SCHEMA_VERSION,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.containment_findings import (
    _casefold_spelling_findings,
    _containment_finding,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.git_utils import _hash_material
from anomalon.omega_engine.operations.use_cases.packaging.inventory.overlay import (
    _has_symlink_component,
    _safe_repo_relative,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.validator import _lock_manifest_sha256

_LOCKED_FILE_CODES = {
    "retained": {
        "unsafe": "unsafe-retained-source-symlink",
        "missing": "missing-retained-source",
        "unreadable": "unreadable-retained-source",
        "length": "retained-source-length-mismatch",
        "hash": "retained-source-hash-mismatch",
    },
    "external_local": {
        "unsafe": "unsafe-external-local-source-symlink",
        "missing": "missing-external-local-source",
        "unreadable": "unreadable-external-local-source",
        "length": "external-local-source-length-mismatch",
        "hash": "external-local-source-hash-mismatch",
    },
    "containment": {
        "unsafe": "unsafe-containment-symlink",
        "missing": "missing-containment-file",
        "unreadable": "unreadable-containment-file",
        "length": "containment-length-mismatch",
        "hash": "containment-hash-mismatch",
    },
    "post_state": {
        "unsafe": "unsafe-post-state-source-symlink",
        "missing": "missing-post-state-source",
        "unreadable": "unreadable-post-state-source",
        "length": "post-state-length-mismatch",
        "hash": "post-state-hash-mismatch",
    },
}

_PRIOR_FIELDS = {
    "prior_containment_lock_path",
    "prior_containment_lock_sha256",
    "prior_source_assets_sha256",
    "overlay_asset_count",
}
_CRITICAL_PRIOR_FIELDS = (
    "asset_id",
    "path",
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
)


def _verify_output_bindings(
    lock: dict[str, Any], out_dir: Path
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    expected = tuple(name for name in OUTPUT_NAMES if name != "source-assets.lock.json")
    bindings = lock.get("output_bindings")
    rows = bindings.get("bound_outputs") if isinstance(bindings, dict) else None
    if (
        not isinstance(bindings, dict)
        or bindings.get("self_verification") != LOCK_SELF_VERIFICATION_NOTE
    ):
        findings.append(
            _containment_finding(
                "invalid-lock-self-verification",
                "source-assets.lock.json",
                "Lock must state its non-recursive self-verification boundary exactly.",
            )
        )
    if not isinstance(rows, list):
        findings.append(
            _containment_finding(
                "missing-output-bindings",
                "source-assets.lock.json",
                "Source lock must bind the seven non-lock A00 outputs.",
            )
        )
        return findings
    seen: set[str] = set()
    for row in rows:
        _verify_one_binding(row, expected, seen, out_dir, findings)
    for missing in sorted(set(expected) - seen):
        findings.append(
            _containment_finding(
                "missing-output-binding",
                missing,
                "Required non-lock A00 output has no binding.",
            )
        )
    return findings


def _verify_one_binding(
    row: object,
    expected: tuple[str, ...],
    seen: set[str],
    out_dir: Path,
    findings: list[dict[str, str]],
) -> None:
    name = _binding_name(row, expected, seen, findings)
    if name is None:
        return
    seen.add(name)
    data = _read_bound_output(out_dir, name, findings)
    if data is None:
        return
    _check_bound_bytes(row, name, data, findings)


def _binding_name(
    row: object, expected: tuple[str, ...], seen: set[str], findings: list[dict[str, str]]
) -> str | None:
    if not isinstance(row, dict) or not isinstance(row.get("path"), str):
        findings.append(
            _containment_finding(
                "invalid-output-binding",
                "source-assets.lock.json",
                "Every output binding must be an object with a path.",
            )
        )
        return None
    name = row["path"]
    if name not in expected or name in seen or PurePosixPath(name).name != name:
        findings.append(
            _containment_finding(
                "invalid-output-binding-path",
                name,
                "Output binding path is unexpected, duplicated, or not a basename.",
            )
        )
        return None
    return name


def _read_bound_output(
    out_dir: Path, name: str, findings: list[dict[str, str]]
) -> bytes | None:
    target = out_dir / name
    if target.is_symlink() or not target.is_file():
        findings.append(
            _containment_finding(
                "missing-or-unsafe-bound-output",
                name,
                "Bound A00 output is absent, not a file, or a symlink.",
            )
        )
        return None
    try:
        return target.read_bytes()
    except OSError:
        findings.append(
            _containment_finding(
                "unreadable-bound-output",
                name,
                "Bound A00 output cannot be read.",
            )
        )
        return None


def _check_bound_bytes(
    row: dict[str, Any], name: str, data: bytes, findings: list[dict[str, str]]
) -> None:
    if not isinstance(row.get("bytes"), int) or row.get("bytes") != len(data):
        findings.append(
            _containment_finding(
                "bound-output-length-mismatch",
                name,
                "Bound A00 output byte length differs from the lock.",
            )
        )
    if (
        not isinstance(row.get("sha256"), str)
        or row.get("sha256") != hashlib.sha256(data).hexdigest()
    ):
        findings.append(
            _containment_finding(
                "bound-output-hash-mismatch",
                name,
                "Bound A00 output SHA-256 differs from the lock.",
            )
        )


def _verify_inventory_lock_membership(
    out_dir: Path, lock: dict[str, Any], entries: list[dict[str, Any]]
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    inventory_path = out_dir / "inventory.json"
    try:
        inventory = json.loads(inventory_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return [
            _containment_finding(
                "inventory-membership-unreadable",
                "inventory.json",
                "Bound inventory cannot be parsed for lock membership verification.",
            )
        ]
    inventory_entries = inventory.get("assets") if isinstance(inventory, dict) else None
    if not isinstance(inventory_entries, list) or not all(
        isinstance(entry, dict) for entry in inventory_entries
    ):
        return [
            _containment_finding(
                "inventory-membership-invalid",
                "inventory.json",
                "Bound inventory assets must be an array of objects.",
            )
        ]
    if inventory.get("source") != lock.get("source"):
        findings.append(
            _containment_finding(
                "inventory-source-provenance-mismatch",
                "inventory.json",
                "Bound inventory source provenance differs from the source lock.",
            )
        )

    def path_map(rows: list[dict[str, Any]]) -> dict[str, str]:
        result: dict[str, str] = {}
        for row in rows:
            value = row.get("path")
            if isinstance(value, str):
                result[value.casefold()] = value
        return result

    lock_paths = path_map(entries)
    inventory_paths = path_map(inventory_entries)
    for key in sorted(inventory_paths.keys() - lock_paths.keys()):
        findings.append(
            _containment_finding(
                "inventory-asset-missing-from-lock",
                inventory_paths[key],
                "Bound inventory asset has disappeared from the current source lock.",
            )
        )
    for key in sorted(lock_paths.keys() - inventory_paths.keys()):
        findings.append(
            _containment_finding(
                "lock-asset-missing-from-inventory",
                lock_paths[key],
                "Current source lock asset is absent from the bound inventory.",
            )
        )
    return findings


def _verify_prior_lock_binding(
    root: Path, lock: dict[str, Any], entries: list[dict[str, Any]]
) -> list[dict[str, str]]:
    source = lock.get("source")
    if not isinstance(source, dict):
        return [
            _containment_finding(
                "invalid-source-provenance",
                "source-assets.lock.json",
                "Source lock must declare its census or overlay provenance.",
            )
        ]
    mode_findings = _prior_mode_findings(source, entries)
    if mode_findings is not None:
        return mode_findings
    loaded = _load_bound_prior_lock(root, source)
    if isinstance(loaded, list):
        return loaded
    findings: list[dict[str, str]] = []
    prior_relative, prior_bytes, prior = loaded
    _note_prior_file_hash(source, prior_relative, prior_bytes, findings)
    if not _prior_envelope_ok(prior, prior_relative, findings):
        return findings
    if not _prior_assets_ok(prior, prior_relative, findings):
        return findings
    prior_entries = list(prior["assets"])
    _note_prior_manifest(source, prior, prior_entries, prior_relative, findings)
    _reconcile_overlay_paths(source, entries, prior_entries, findings)
    _reconcile_prior_asset_contracts(entries, prior_entries, prior_relative, findings)
    return findings


def _prior_mode_findings(
    source: dict[str, Any], entries: list[dict[str, Any]]
) -> list[dict[str, str]] | None:
    mode = source.get("mode")
    if mode == "live-worktree-census":
        return _live_census_provenance_findings(source, entries)
    if mode != "contained-source-overlay":
        return [
            _containment_finding(
                "invalid-source-provenance-mode",
                "source-assets.lock.json",
                "Source provenance mode is outside the closed A00 vocabulary.",
            )
        ]
    return None


def _live_census_provenance_findings(
    source: dict[str, Any], entries: list[dict[str, Any]]
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    if _PRIOR_FIELDS.intersection(source):
        findings.append(
            _containment_finding(
                "live-census-has-prior-provenance",
                "source-assets.lock.json",
                "Live census provenance cannot carry prior-lock or overlay fields.",
            )
        )
    for entry in entries:
        _note_live_census_row(entry, findings)
    return findings


def _note_live_census_row(entry: dict[str, Any], findings: list[dict[str, str]]) -> None:
    path = entry.get("path")
    if not isinstance(path, str):
        return
    if entry.get("observed_from") != "live-worktree" or entry.get("physical_storage_path") != path:
        findings.append(
            _containment_finding(
                "live-census-has-overlay-provenance",
                path,
                "Live census rows must be observed at their exact logical paths.",
            )
        )


def _prior_path_forbidden(root: Path, prior_relative: PurePosixPath) -> bool:
    rendered = prior_relative.as_posix()
    if rendered.startswith(".agents/quarantine/") or rendered.startswith(".agents/archive/"):
        return True
    return _has_symlink_component(root, prior_relative)


def _load_bound_prior_lock(
    root: Path, source: dict[str, Any]
) -> list[dict[str, str]] | tuple[str, bytes, dict[str, Any]]:
    prior_value = source.get("prior_containment_lock_path")
    prior_relative = _safe_repo_relative(prior_value)
    if prior_relative is None or _prior_path_forbidden(root, prior_relative):
        return [
            _containment_finding(
                "prior-lock-path-missing-or-unsafe",
                str(prior_value),
                "Overlay provenance must bind a safe repository-relative prior lock path.",
            )
        ]
    prior_path = root / Path(*prior_relative.parts)
    rendered = prior_relative.as_posix()
    if prior_path.is_symlink() or not prior_path.is_file():
        return [
            _containment_finding(
                "prior-lock-path-missing-or-unsafe",
                rendered,
                "Bound prior containment lock is absent, not a file, or a symlink.",
            )
        ]
    try:
        prior_bytes = prior_path.read_bytes()
        prior = json.loads(prior_bytes.decode("utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return [
            _containment_finding(
                "prior-lock-unreadable",
                rendered,
                "Bound prior containment lock is not readable UTF-8 JSON.",
            )
        ]
    return rendered, prior_bytes, prior


def _note_prior_file_hash(
    source: dict[str, Any],
    prior_relative: str,
    prior_bytes: bytes,
    findings: list[dict[str, str]],
) -> None:
    if source.get("prior_containment_lock_sha256") != hashlib.sha256(prior_bytes).hexdigest():
        findings.append(
            _containment_finding(
                "prior-lock-file-hash-mismatch",
                prior_relative,
                "Bound prior lock bytes differ from overlay provenance.",
            )
        )


def _prior_envelope_ok(
    prior: object, prior_relative: str, findings: list[dict[str, str]]
) -> bool:
    if (
        not isinstance(prior, dict)
        or prior.get("schema_version") != SCHEMA_VERSION
        or prior.get("phase") != "A00"
        or prior.get("authority_claim") != "None"
    ):
        findings.append(
            _containment_finding(
                "prior-lock-invalid-envelope",
                prior_relative,
                "Bound prior lock does not match the current A00 no-authority envelope.",
            )
        )
        return False
    return True


def _prior_assets_ok(
    prior: dict[str, Any],
    prior_relative: str,
    findings: list[dict[str, str]],
) -> bool:
    prior_rows_value = prior.get("assets")
    if not isinstance(prior_rows_value, list) or not all(
        isinstance(entry, dict) for entry in prior_rows_value
    ):
        findings.append(
            _containment_finding(
                "prior-lock-invalid-assets",
                prior_relative,
                "Bound prior lock assets must be an array of objects.",
            )
        )
        return False
    return True


def _note_prior_manifest(
    source: dict[str, Any],
    prior: dict[str, Any],
    prior_entries: list[dict[str, Any]],
    prior_relative: str,
    findings: list[dict[str, str]],
) -> None:
    prior_manifest = _lock_manifest_sha256(prior_entries)
    if (
        prior.get("asset_count") != len(prior_entries)
        or prior.get("source_assets_sha256") != prior_manifest
        or source.get("prior_source_assets_sha256") != prior_manifest
    ):
        findings.append(
            _containment_finding(
                "prior-lock-manifest-mismatch",
                prior_relative,
                "Bound prior lock count or manifest does not match overlay provenance.",
            )
        )


def _reconcile_overlay_paths(
    source: dict[str, Any],
    entries: list[dict[str, Any]],
    prior_entries: list[dict[str, Any]],
    findings: list[dict[str, str]],
) -> None:
    prior_by_path, expected_overlay_paths = _index_prior_entries(prior_entries, findings)
    actual_overlay_entries = [
        entry for entry in entries if entry.get("observed_from") == "contained-source-overlay"
    ]
    _note_overlay_count(source, expected_overlay_paths, actual_overlay_entries, findings)
    for entry in entries:
        _check_one_overlay_row(entry, expected_overlay_paths, prior_by_path, findings)


def _index_prior_entries(
    prior_entries: list[dict[str, Any]], findings: list[dict[str, str]]
) -> tuple[dict[str, dict[str, Any]], dict[str, tuple[str, str]]]:
    prior_by_path: dict[str, dict[str, Any]] = {}
    expected_overlay_paths: dict[str, tuple[str, str]] = {}
    for prior_entry in prior_entries:
        _index_one_prior_entry(prior_entry, prior_by_path, expected_overlay_paths, findings)
    return prior_by_path, expected_overlay_paths


def _index_one_prior_entry(
    prior_entry: dict[str, Any],
    prior_by_path: dict[str, dict[str, Any]],
    expected_overlay_paths: dict[str, tuple[str, str]],
    findings: list[dict[str, str]],
) -> None:
    path_value = prior_entry.get("path")
    if not isinstance(path_value, str):
        return
    key = path_value.casefold()
    if key in prior_by_path:
        findings.append(
            _containment_finding(
                "duplicate-prior-lock-path",
                path_value,
                "Bound prior lock contains duplicate case-folded logical paths.",
            )
        )
        return
    prior_by_path[key] = prior_entry
    storage_target = prior_entry.get("containment_target")
    if not isinstance(storage_target, str):
        storage_target = prior_entry.get("preserved_original_target")
    if isinstance(storage_target, str):
        expected_overlay_paths[key] = (path_value, storage_target)


def _note_overlay_count(
    source: dict[str, Any],
    expected_overlay_paths: dict[str, tuple[str, str]],
    actual_overlay_entries: list[dict[str, Any]],
    findings: list[dict[str, str]],
) -> None:
    overlay_count = source.get("overlay_asset_count")
    if (
        type(overlay_count) is not int
        or overlay_count != len(expected_overlay_paths)
        or overlay_count != len(actual_overlay_entries)
    ):
        findings.append(
            _containment_finding(
                "overlay-asset-count-mismatch",
                "source-assets.lock.json",
                "Overlay count must exactly match prior storage rows and current overlay rows.",
            )
        )


def _check_one_overlay_row(
    entry: dict[str, Any],
    expected_overlay_paths: dict[str, tuple[str, str]],
    prior_by_path: dict[str, dict[str, Any]],
    findings: list[dict[str, str]],
) -> None:
    path_value = entry.get("path")
    if not isinstance(path_value, str):
        return
    expected_overlay = expected_overlay_paths.get(path_value.casefold())
    if expected_overlay is None:
        _check_non_overlay_row(entry, path_value, prior_by_path, findings)
        return
    expected_path, expected_storage = expected_overlay
    if (
        path_value != expected_path
        or entry.get("observed_from") != "contained-source-overlay"
        or entry.get("physical_storage_path") != expected_storage
    ):
        findings.append(
            _containment_finding(
                "overlay-row-provenance-mismatch",
                path_value,
                "Prior storage row must retain exact overlay observation provenance.",
            )
        )


def _check_non_overlay_row(
    entry: dict[str, Any],
    path_value: str,
    prior_by_path: dict[str, dict[str, Any]],
    findings: list[dict[str, str]],
) -> None:
    observed_from = entry.get("observed_from")
    if observed_from == "contained-source-overlay":
        findings.append(
            _containment_finding(
                "overlay-row-missing-prior",
                path_value,
                "Overlay-observed row has no storage-backed row in the bound prior lock.",
            )
        )
        return
    if observed_from != "prior-lock-observation":
        return
    prior_entry = prior_by_path.get(path_value.casefold())
    if prior_entry is None or prior_entry.get("disposition") != "ExternalLocal":
        findings.append(
            _containment_finding(
                "prior-observation-row-provenance-mismatch",
                path_value,
                "Historical prior observation is not a bound ExternalLocal row.",
            )
        )


def _reconcile_prior_asset_contracts(
    entries: list[dict[str, Any]],
    prior_entries: list[dict[str, Any]],
    prior_relative: str,
    findings: list[dict[str, str]],
) -> None:
    current_by_path = {
        entry["path"].casefold(): entry
        for entry in entries
        if isinstance(entry.get("path"), str)
    }
    for prior_entry in prior_entries:
        _check_prior_asset_contract(prior_entry, current_by_path, prior_relative, findings)


def _check_prior_asset_contract(
    prior_entry: dict[str, Any],
    current_by_path: dict[str, dict[str, Any]],
    prior_relative: str,
    findings: list[dict[str, str]],
) -> None:
    path_value = prior_entry.get("path")
    if not isinstance(path_value, str):
        findings.append(
            _containment_finding(
                "prior-lock-invalid-asset-path",
                prior_relative,
                "Bound prior lock contains an asset without a logical path.",
            )
        )
        return
    current = current_by_path.get(path_value.casefold())
    if current is None:
        findings.append(
            _containment_finding(
                "prior-asset-missing-from-current-lock",
                path_value,
                "Prior logical asset has disappeared from the current overlay lock.",
            )
        )
        return
    if prior_entry.get("disposition") == "ExternalLocal":
        _note_external_observation(current, path_value, findings)
    if any(current.get(field) != prior_entry.get(field) for field in _CRITICAL_PRIOR_FIELDS):
        findings.append(
            _containment_finding(
                "prior-asset-preimage-contract-mismatch",
                path_value,
                "Current lock changed a prior logical asset or critical preimage contract.",
            )
        )


def _note_external_observation(
    current: dict[str, Any], path_value: str, findings: list[dict[str, str]]
) -> None:
    if (
        current.get("observed_from") != "prior-lock-observation"
        or current.get("physical_storage_path") != path_value
    ):
        findings.append(
            _containment_finding(
                "external-local-prior-observation-mismatch",
                path_value,
                "ExternalLocal row does not match its present or historical prior observation state.",
            )
        )


def _verify_locked_file(
    root: Path,
    relative: PurePosixPath,
    *,
    expected_bytes: object,
    expected_sha256: object,
    role: str,
    hash_mode: str = EXACT_RAW_HASH_MODE,
) -> tuple[bool, list[dict[str, str]]]:
    codes = _LOCKED_FILE_CODES[role]
    rendered = relative.as_posix()
    findings: list[dict[str, str]] = []
    if _has_symlink_component(root, relative):
        findings.append(
            _containment_finding(
                codes["unsafe"],
                rendered,
                "Locked path or one of its path components is a symlink.",
            )
        )
        return False, findings
    target = root / Path(*relative.parts)
    if not target.is_file():
        findings.append(
            _containment_finding(
                codes["missing"],
                rendered,
                "Expected locked file is absent or not a regular file.",
            )
        )
        return False, findings
    try:
        data = target.read_bytes()
    except OSError:
        findings.append(
            _containment_finding(
                codes["unreadable"], rendered, "Expected locked file cannot be read."
            )
        )
        return False, findings
    return _locked_receipt(data, rendered, codes, expected_bytes, expected_sha256, hash_mode, findings)


def _locked_receipt(
    data: bytes,
    rendered: str,
    codes: dict[str, str],
    expected_bytes: object,
    expected_sha256: object,
    hash_mode: str,
    findings: list[dict[str, str]],
) -> tuple[bool, list[dict[str, str]]]:
    receipt_data = _hash_material(data, hash_mode)
    valid = True
    if not isinstance(expected_bytes, int) or expected_bytes != len(receipt_data):
        valid = False
        findings.append(
            _containment_finding(
                codes["length"],
                rendered,
                f"Byte length under {hash_mode} differs from the source lock.",
            )
        )
    digest = hashlib.sha256(receipt_data).hexdigest()
    if not isinstance(expected_sha256, str) or expected_sha256 != digest:
        valid = False
        findings.append(
            _containment_finding(
                codes["hash"],
                rendered,
                f"SHA-256 under {hash_mode} differs from the source lock.",
            )
        )
    return valid, findings


def _verify_containment_root_membership(
    root: Path, expected_targets: set[str]
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    physical_paths: set[str] = set()
    for relative_root in (".agents/quarantine", ".agents/archive"):
        _scan_containment_root(root, relative_root, physical_paths, findings)
    _note_unreferenced_containment(physical_paths, expected_targets, findings)
    return findings


def _scan_containment_root(
    root: Path, relative_root: str, physical_paths: set[str], findings: list[dict[str, str]]
) -> None:
    surface = root / Path(*PurePosixPath(relative_root).parts)
    if not os.path.lexists(surface):
        return
    if surface.is_symlink() or not surface.is_dir():
        findings.append(
            _containment_finding(
                "unsafe-containment-root",
                relative_root,
                "Containment root is not a directory or is a symlink.",
            )
        )
        return
    for directory, directory_names, file_names in os.walk(
        surface, topdown=True, followlinks=False
    ):
        _scan_containment_directory(root, Path(directory), directory_names, file_names, physical_paths, findings)


def _scan_containment_directory(
    root: Path,
    directory_path: Path,
    directory_names: list[str],
    file_names: list[str],
    physical_paths: set[str],
    findings: list[dict[str, str]],
) -> None:
    traversable: list[str] = []
    for name in sorted(directory_names, key=str.casefold):
        _note_containment_dir(root, directory_path / name, traversable, findings)
    directory_names[:] = traversable
    for name in sorted(file_names, key=str.casefold):
        physical_paths.add((directory_path / name).relative_to(root).as_posix())


def _note_containment_dir(
    root: Path, child: Path, traversable: list[str], findings: list[dict[str, str]]
) -> None:
    child_relative = child.relative_to(root).as_posix()
    if child.is_symlink():
        findings.append(
            _containment_finding(
                "unreferenced-containment-symlink",
                child_relative,
                "Containment root contains an unreferenced symlink.",
            )
        )
        return
    traversable.append(child.name)


def _note_unreferenced_containment(
    physical_paths: set[str], expected_targets: set[str], findings: list[dict[str, str]]
) -> None:
    gitkeep_paths = {path for path in physical_paths if PurePosixPath(path).name == ".gitkeep"}
    intended_paths = {*expected_targets, *CONTAINMENT_ROOT_METADATA, *gitkeep_paths}
    findings.extend(
        _casefold_spelling_findings(
            physical_paths,
            intended_paths,
            collision_code="containment-casefold-collision",
            mismatch_code="containment-target-spelling-mismatch",
            surface_label="Containment census",
        )
    )
    intended_keys = {path.casefold() for path in intended_paths}
    for path in sorted(physical_paths):
        if path in intended_paths or path.casefold() in intended_keys:
            continue
        findings.append(
            _containment_finding(
                "unreferenced-containment-target",
                path,
                "Containment file is not referenced by any current lock asset.",
            )
        )
