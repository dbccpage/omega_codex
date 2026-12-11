"""Minimal template required-field validation (C2S1-003).

Does not mint authority. AuthorityEffect: None.
"""

from __future__ import annotations



from pathlib import Path
from typing import Any

try:
    import yaml
except ImportError:  # pragma: no cover
    yaml = None  # type: ignore


REQUIRED_TOP = (
    "schema_version",
    "contract_id",
    "title",
    "kind",
    "status",
    "layer",
    "descriptor",
)

REQUIRED_DESCRIPTOR = (
    "authority_effect",
    "evidence_ceiling",
    "runtime_enforcement",
    "customer_claim_allowed",
    "terminals",
    "refusals",
    "operator_classes",
)


def load_yaml(path: Path) -> dict[str, Any]:
    if yaml is None:
        raise RuntimeError("PyYAML required for template validation")
    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError("template root must be a mapping")
    return data


def validate_minimal_template(data: dict[str, Any]) -> list[str]:
    """Return list of finding strings; empty means PASS (zero findings)."""
    findings: list[str] = []
    for key in REQUIRED_TOP:
        if key not in data:
            findings.append(f"missing top-level field: {key}")
    if data.get("schema_version") != "omega.contract.v1":
        findings.append("schema_version must be omega.contract.v1")
    desc = data.get("descriptor")
    if not isinstance(desc, dict):
        findings.append("descriptor must be a mapping")
        return findings
    for key in REQUIRED_DESCRIPTOR:
        if key not in desc:
            findings.append(f"missing descriptor.{key}")
    if str(desc.get("authority_effect", "")).lower() not in {"none", "None"}:
        findings.append("descriptor.authority_effect must be none")
    doctrine = data.get("doctrine")
    if isinstance(doctrine, dict):
        non_role = doctrine.get("non_role")
        if not non_role:
            findings.append("doctrine.non_role must be non-empty (anti-theater)")
    else:
        findings.append("doctrine mapping required for anti-theater template")
    return findings


def validate_path(path: Path) -> list[str]:
    return validate_minimal_template(load_yaml(path))
