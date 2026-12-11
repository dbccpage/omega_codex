#!/usr/bin/env python3
"""Republication Checklist Integrity Gate (CI/CD and Pre-Commit).

AuthorityEffect: None.
Origin: omega_engine_research_papers/use_cases/paper_review
Claim: urn:omega:paper:republication_checklist_gate:v1
Scope Fence: What this file does not claim: Verifies YAML specification integrity and runtime bindings; does not certify paper content correctness.

Verifies the integrity, totality, and schema compliance of the declarative
republication checklist specification (republication_checklist.yaml) and its
bidirectional binding to Python verification runtimes (checklist.py and domain models).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import yaml

from omega_engine_operations.infrastructure.cicd.codex_research_root import (
    CODEX_RESEARCH_PACKAGE_ABSENT,
    codex_research_package,
    install_research_package,
)


def _checklist_yaml_paths() -> tuple[Path, Path] | None:
    package = codex_research_package()
    if package is None:
        return None
    return (
        package / "use_cases" / "paper_review" / "republication_checklist.yaml",
        package / "domain" / "models" / "republication_checklist.yaml",
    )

EXPECTED_SCHEMA = "omega.paper-republication-checklist.v1"
VALID_METHODS = frozenset({"static", "review", "execution", "authorization"})
VALID_CHANNELS = frozenset("ABCDEFGHI")
ID_PATTERN = re.compile(r"^[A-I]\d{2}$")


@dataclass(frozen=True)
class ChecklistGateReceipt:
    """Typed machine receipt for republication checklist gate evaluation."""

    gate_name: str = "republication_checklist_v1"
    status: str = "PASS"  # "PASS" or "FAIL"
    authority_effect: str = "None"
    yaml_paths_checked: Tuple[str, ...] = ()
    schema_version: str = EXPECTED_SCHEMA
    total_channels: int = 9
    total_checks: int = 52
    parity_verified: bool = True
    runtime_binding_verified: bool = True
    errors: Tuple[str, ...] = ()
    warnings: Tuple[str, ...] = ()

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def _note_yaml_files(errors: List[str], checked_paths: List[str]) -> None:
    # 1. Existence and regularity checks
    pair = _checklist_yaml_paths()
    if pair is None:
        errors.append(CODEX_RESEARCH_PACKAGE_ABSENT)
        return
    use_cases_yaml, domain_yaml = pair
    if not use_cases_yaml.is_file():
        errors.append(f"Primary companion YAML missing at: {use_cases_yaml}")
    else:
        checked_paths.append(str(use_cases_yaml))
    if not domain_yaml.is_file():
        errors.append(f"Domain model YAML missing at: {domain_yaml}")
    else:
        checked_paths.append(str(domain_yaml))


def _note_parity(errors: List[str]) -> tuple[bool, bytes]:
    # 2. Bit-for-bit parity check between dual-home YAML files
    pair = _checklist_yaml_paths()
    if pair is None:
        errors.append(CODEX_RESEARCH_PACKAGE_ABSENT)
        return False, b""
    use_cases_yaml, domain_yaml = pair
    bytes_uc = use_cases_yaml.read_bytes()
    bytes_dm = domain_yaml.read_bytes()
    parity_ok = bytes_uc == bytes_dm
    if not parity_ok:
        sha_uc = hashlib.sha256(bytes_uc).hexdigest()
        sha_dm = hashlib.sha256(bytes_dm).hexdigest()
        errors.append(
            f"Dual-home YAML parity drift: use_cases sha256={sha_uc} != domain sha256={sha_dm}"
        )
    return parity_ok, bytes_uc


def _fail_receipt(
    checked_paths: List[str],
    errors: List[str],
    warnings: List[str],
    *,
    parity_verified: bool | None = None,
) -> ChecklistGateReceipt:
    if parity_verified is None:
        return ChecklistGateReceipt(
            status="FAIL",
            yaml_paths_checked=tuple(checked_paths),
            errors=tuple(errors),
            warnings=tuple(warnings),
        )
    return ChecklistGateReceipt(
        status="FAIL",
        yaml_paths_checked=tuple(checked_paths),
        parity_verified=parity_verified,
        errors=tuple(errors),
        warnings=tuple(warnings),
    )


def _load_checklist_mapping(
    errors: List[str],
    checked_paths: List[str],
    warnings: List[str],
    parity_ok: bool,
    bytes_uc: bytes,
) -> tuple[ChecklistGateReceipt | None, dict | None]:
    # 3. YAML syntax & schema verification
    try:
        data = yaml.safe_load(bytes_uc.decode("utf-8"))
    except (UnicodeDecodeError, yaml.YAMLError, ValueError) as exc:
        errors.append(f"YAML parsing failed: {exc}")
        return _fail_receipt(checked_paths, errors, warnings, parity_verified=parity_ok), None
    if not isinstance(data, dict):
        errors.append("Top-level YAML structure must be a mapping dictionary")
        return _fail_receipt(checked_paths, errors, warnings, parity_verified=parity_ok), None
    return None, data


def _note_schema(errors: List[str], data: dict) -> str:
    schema_version = str(data.get("schema_version", ""))
    if schema_version != EXPECTED_SCHEMA:
        errors.append(f"Expected schema_version '{EXPECTED_SCHEMA}', got '{schema_version}'")
    authority = str(data.get("authority_effect", ""))
    if authority != "None":
        errors.append(f"AuthorityEffect must be 'None', got '{authority}'")
    return schema_version


def _note_channel_fields(errors: List[str], channels: dict) -> None:
    for code, info in channels.items():
        if not isinstance(info, dict):
            errors.append(f"Channel {code} definition must be a mapping")
            continue
        if not info.get("name"):
            errors.append(f"Channel {code} missing required 'name'")
        if not info.get("description"):
            errors.append(f"Channel {code} missing required 'description'")


def _note_channels(errors: List[str], data: dict) -> object:
    # 4. Evidence Channels verification
    channels = data.get("channels", {})
    if not isinstance(channels, dict):
        errors.append("channels section must be a dictionary")
        return channels
    found_channels = set(channels.keys())
    if found_channels != VALID_CHANNELS:
        missing = VALID_CHANNELS - found_channels
        extra = found_channels - VALID_CHANNELS
        errors.append(f"Channels mismatch: missing {sorted(missing)}, unexpected {sorted(extra)}")
    _note_channel_fields(errors, channels)
    return channels


def _note_check_item(errors: List[str], idx: int, item: object, seen_ids: set) -> None:
    if not isinstance(item, dict):
        errors.append(f"Check item at index {idx} is not a dictionary")
        return
    cid = item.get("id")
    if not cid or not ID_PATTERN.match(str(cid)):
        errors.append(f"Item {idx} has invalid id: {cid!r} (must match ^[A-I]\\d{{2}}$)")
        return
    if cid in seen_ids:
        errors.append(f"Duplicate check id: {cid}")
    seen_ids.add(cid)
    channel = item.get("channel")
    if channel != cid[0]:
        errors.append(f"Item {cid} channel '{channel}' does not match ID prefix '{cid[0]}'")
    method = item.get("method")
    if method not in VALID_METHODS:
        errors.append(f"Item {cid} method '{method}' invalid (must be one of {sorted(VALID_METHODS)})")
    req = item.get("requirement")
    if not req or not isinstance(req, str):
        errors.append(f"Item {cid} missing valid requirement string")


def _note_checks(errors: List[str], data: dict) -> list:
    # 5. Checklist Items verification
    checks = data.get("checks", [])
    if not isinstance(checks, list):
        errors.append("checks section must be a list")
        checks = []
    if len(checks) != 52:
        errors.append(f"Expected exactly 52 checklist items, found {len(checks)}")
    seen_ids: set = set()
    for idx, item in enumerate(checks):
        _note_check_item(errors, idx, item, seen_ids)
    return checks


def _note_positive(errors: List[str], cfg: dict, key: str) -> None:
    value = cfg.get(key)
    if not isinstance(value, int) or value <= 0:
        errors.append(f"Invalid {key}: {value}")


def _note_configuration(errors: List[str], data: dict) -> None:
    # 6. Configuration section verification
    cfg = data.get("configuration", {})
    if not isinstance(cfg, dict):
        errors.append("configuration section must be a dictionary")
        return
    _note_positive(errors, cfg, "max_file_bytes")
    _note_positive(errors, cfg, "max_payload_bytes")
    _note_positive(errors, cfg, "max_path_length")
    cache_dirs = cfg.get("cache_directories", [])
    if not isinstance(cache_dirs, list) or len(cache_dirs) < 5:
        errors.append(f"cache_directories must be a non-empty list, found {len(cache_dirs)}")
    req_files = cfg.get("required_files", [])
    if not isinstance(req_files, list) or "README.md" not in req_files:
        errors.append("required_files must contain README.md")


def _note_runtime_binding(errors: List[str]) -> bool:
    # 7. Runtime binding verification (ensure checklist.py and domain model load cleanly)
    runtime_ok = True
    if not install_research_package():
        errors.append(CODEX_RESEARCH_PACKAGE_ABSENT)
        return False
    try:
        from omega_engine_research_papers.use_cases.paper_review import checklist
        if len(checklist.CATALOG) != 52:
            errors.append(f"checklist.py CATALOG has {len(checklist.CATALOG)} items, expected 52")
            runtime_ok = False
        if checklist.CATALOG_VERSION != EXPECTED_SCHEMA:
            errors.append(
                f"checklist.py CATALOG_VERSION '{checklist.CATALOG_VERSION}' != '{EXPECTED_SCHEMA}'"
            )
            runtime_ok = False
        from omega_engine_research_papers.domain.models.republication_checklist import (
            get_checklist_catalog,
        )
        cat = get_checklist_catalog()
        cat.validate()
        if len(cat.items) != 52:
            errors.append(f"get_checklist_catalog() returned {len(cat.items)} items, expected 52")
            runtime_ok = False
    except (
        ImportError,
        AttributeError,
        OSError,
        ValueError,
        TypeError,
        RuntimeError,
        KeyError,
    ) as exc:
        errors.append(f"Runtime binding validation raised exception: {exc}")
        runtime_ok = False
    return runtime_ok


def evaluate_checklist_gate() -> ChecklistGateReceipt:
    """Evaluate all structural, totality, and binding invariants for republication_checklist.yaml."""
    errors: List[str] = []
    warnings: List[str] = []
    checked_paths: List[str] = []
    _note_yaml_files(errors, checked_paths)
    if errors:
        return _fail_receipt(checked_paths, errors, warnings)
    parity_ok, bytes_uc = _note_parity(errors)
    early, data = _load_checklist_mapping(errors, checked_paths, warnings, parity_ok, bytes_uc)
    if early is not None:
        return early
    schema_version = _note_schema(errors, data)
    channels = _note_channels(errors, data)
    checks = _note_checks(errors, data)
    _note_configuration(errors, data)
    runtime_ok = _note_runtime_binding(errors)
    status = "PASS" if not errors else "FAIL"
    return ChecklistGateReceipt(
        status=status,
        yaml_paths_checked=tuple(checked_paths),
        schema_version=schema_version,
        total_channels=len(channels) if isinstance(channels, dict) else 0,
        total_checks=len(checks),
        parity_verified=parity_ok,
        runtime_binding_verified=runtime_ok,
        errors=tuple(errors),
        warnings=tuple(warnings),
    )


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m omega_engine_operations.use_cases.cicd.republication_checklist_gate",
        description="Verify the canonical republication_checklist.yaml schema and runtime bindings.",
    )
    parser.add_argument("--json", action="store_true", help="Output machine-readable JSON receipt")
    parser.add_argument("--quiet", action="store_true", help="Suppress non-error output")
    args = parser.parse_args(argv)

    receipt = evaluate_checklist_gate()

    if args.json:
        print(json.dumps(receipt.to_dict(), indent=2))
    elif not args.quiet:
        print("\n" + "=" * 70)
        print("REPUBLICATION CHECKLIST GATE RECEIPT")
        print("=" * 70)
        print(f"Gate Status        : {receipt.status}")
        print(f"Schema Version     : {receipt.schema_version}")
        print(f"Channels Verified  : {receipt.total_channels} / 9")
        print(f"Checks Verified    : {receipt.total_checks} / 52")
        print(f"Dual-Home Parity   : {'PASS' if receipt.parity_verified else 'FAIL'}")
        print(f"Runtime Bindings   : {'PASS' if receipt.runtime_binding_verified else 'FAIL'}")
        print(f"AuthorityEffect    : {receipt.authority_effect}")
        if receipt.errors:
            print("\nErrors:")
            for err in receipt.errors:
                print(f"  - ❌ {err}")
        print("=" * 70 + "\n")

    return 0 if receipt.status == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
