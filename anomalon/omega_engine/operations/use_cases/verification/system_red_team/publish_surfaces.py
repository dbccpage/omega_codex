# -*- coding: utf-8 -*-
"""Route, recovery, Rust, and skill-host surfaces for red-team publication."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import tomllib

ROUTE_SOURCE_FILES = (
    "server.ts",
    "api/routes/solver.py",
    "anomalon/omega_engine/os/entrypoints/api.py",
    "anomalon/omega_engine/operads/controllers/router.py",
    "anomalon/omega_engine/operads/frontend/api/app.py",
)

from anomalon.omega_engine.operations.use_cases.verification.system_red_team.publish import (
    AUTHORITY_EFFECT,
)
from anomalon.omega_engine.operations.use_cases.verification.system_red_team.publish_contracts import (
    _read_tracked_text,
    inventory_file_rows,
)


def _inventory_identity(rows: list[dict[str, Any]], path: str) -> dict[str, Any]:
    for row in rows:
        if row.get("path") == path:
            return {"blob_oid": row.get("blob_oid"), "sha256": row.get("sha256")}
    return {"blob_oid": None, "sha256": None}


def _route_body(lines: list[str], start: int) -> str:
    next_markers = (
        re.compile(r"^\s*app\.(get|post|put|patch|delete)\("),
        re.compile(r"^\s*@(?:app|router)\.(get|post|put|patch|delete)\("),
    )
    end = min(len(lines), start + 90)
    for index in range(start + 1, end):
        if any(pattern.search(lines[index]) for pattern in next_markers):
            end = index
            break
    return "\n".join(lines[start:end])


def _python_route_entries(
    source_root: Path,
    rows: list[dict[str, Any]],
    path: str,
) -> list[dict[str, Any]]:
    text = _read_tracked_text(source_root, path)
    if not text:
        return []
    prefix_match = re.search(r"APIRouter\(\s*prefix\s*=\s*[\"']([^\"']+)[\"']", text)
    prefix = prefix_match.group(1) if prefix_match else ""
    lines = text.splitlines()
    identity = _inventory_identity(rows, path)
    entries: list[dict[str, Any]] = []
    for index, line in enumerate(lines):
        match = re.search(r"@(?P<object>app|router)\.(?P<method>get|post|put|patch|delete)\(", line)
        if not match:
            continue
        window = "\n".join(lines[index : min(len(lines), index + 4)])
        path_match = re.search(r"[\"']([^\"']+)[\"']", window)
        if not path_match:
            continue
        route_path = path_match.group(1)
        object_name = match.group("object")
        full_path = prefix + route_path if object_name == "router" else route_path
        entries.append(
            _classify_route(
                {
                    "method": match.group("method").upper(),
                    "path": full_path,
                    "declared_path": route_path,
                    "source_path": path,
                    "line": index + 1,
                    "framework": "fastapi",
                    "surface": _route_surface(path),
                    **identity,
                },
                _route_body(lines, index),
                text,
            )
        )
    return entries


def _node_route_entries(
    source_root: Path,
    rows: list[dict[str, Any]],
    path: str,
) -> list[dict[str, Any]]:
    text = _read_tracked_text(source_root, path)
    if not text:
        return []
    lines = text.splitlines()
    identity = _inventory_identity(rows, path)
    entries: list[dict[str, Any]] = []
    for index, line in enumerate(lines):
        match = re.search(
            r"app\.(?P<method>get|post|put|patch|delete)\(\s*[\"'](?P<path>[^\"']+)[\"']",
            line,
        )
        if not match:
            continue
        entries.append(
            _classify_route(
                {
                    "method": match.group("method").upper(),
                    "path": match.group("path"),
                    "declared_path": match.group("path"),
                    "source_path": path,
                    "line": index + 1,
                    "framework": "express",
                    "surface": "node-server",
                    **identity,
                },
                _route_body(lines, index),
                text,
            )
        )
    return entries


def _route_surface(path: str) -> str:
    if path.startswith("anomalon/omega_engine/operations/frontend/api/"):
        return "operations-internal-fastapi"
    if path.startswith("anomalon/omega_engine/operads/"):
        return "oewas-fastapi"
    if path.startswith("api/routes/"):
        return "solver-fastapi"
    return "other-http"


def _downstream_paths(body: str) -> list[str]:
    downstream: list[str] = []
    if "callNvidiaNIM" in body:
        downstream.append("provider:nvidia-nim")
    if "WolandSwarmController" in body or "controller.run_bout" in body:
        downstream.append("woland-controller")
    if "compute_sbe_metrics" in body:
        downstream.append("sbe-density-metrics")
    if "PharmacySeeder" in body:
        downstream.append("antibody-ledger")
    if "read_text(" in body or "readFile(" in body or "TemplateResponse" in body:
        downstream.append("filesystem-read")
    if "api.compile_" in body or "api.verify_" in body or "api.validate_" in body:
        downstream.append("oewas-application-api")
    if "request.json()" in body:
        downstream.append("raw-request-json")
    return downstream


def _request_limit(base: dict[str, Any], body: str, whole_file: str) -> str:
    if "express.json({ limit: \"50mb\" })" in whole_file:
        return "express-json-50mb"
    if "BoundedBodyMiddleware" in whole_file and base["surface"] == "operations-internal-fastapi":
        return "bounded-body-64k-plus-admitted-text"
    if "CompileLicensedTermRequest" in body or base["surface"] == "oewas-fastapi":
        return "dto-validation-no-route-byte-ceiling-observed"
    return "UNVERIFIED"


def _classify_route(
    base: dict[str, Any],
    body: str,
    whole_file: str,
) -> dict[str, Any]:
    auth_patterns = (
        "Authorization",
        "Depends(",
        "Security(",
        "HTTPBearer",
        "APIKey",
        "requireAuth",
        "authMiddleware",
        "req.headers.authorization",
    )
    downstream = _downstream_paths(body)
    return {
        **base,
        "caller_auth_observed": any(pattern in body for pattern in auth_patterns),
        "request_limit_observed": _request_limit(base, body, whole_file),
        "provider_dispatch_observed": any(item.startswith("provider:") for item in downstream),
        "native_dispatch_observed": any("native" in item for item in downstream),
        "persistence_or_filesystem_observed": any(
            item in downstream for item in ("filesystem-read", "antibody-ledger")
        ),
        "downstream_paths": downstream,
        "authority_effect": AUTHORITY_EFFECT,
    }


def route_map_summary(source_root: Path, report_root: Path) -> dict[str, Any]:
    rows = inventory_file_rows(report_root)
    routes: list[dict[str, Any]] = []
    for path in ROUTE_SOURCE_FILES:
        if path.endswith(".ts"):
            routes.extend(_node_route_entries(source_root, rows, path))
        else:
            routes.extend(_python_route_entries(source_root, rows, path))
    by_surface: dict[str, int] = {}
    by_limit: dict[str, int] = {}
    for route in routes:
        by_surface[route["surface"]] = by_surface.get(route["surface"], 0) + 1
        limit = str(route.get("request_limit_observed") or "UNVERIFIED")
        by_limit[limit] = by_limit.get(limit, 0) + 1
    return {
        "schema": "omega.system-red-team.http-route-map.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "source_files": list(ROUTE_SOURCE_FILES),
        "total_routes": len(routes),
        "by_surface": dict(sorted(by_surface.items())),
        "by_request_limit": dict(sorted(by_limit.items())),
        "routes_without_caller_auth_observed": sum(
            1 for route in routes if not route["caller_auth_observed"]
        ),
        "provider_dispatch_routes": [
            route for route in routes if route["provider_dispatch_observed"]
        ],
        "resource_or_persistence_routes": [
            route
            for route in routes
            if route["persistence_or_filesystem_observed"]
            or "sbe-density-metrics" in route["downstream_paths"]
        ],
        "routes": sorted(
            routes,
            key=lambda row: (row["source_path"], row["line"], row["method"], row["path"]),
        ),
        "nonclaim": (
            "This is a source-level route map. It does not prove deployment "
            "reachability, reverse-proxy behavior, or live authentication state."
        ),
    }


def route_map_findings(summary: dict[str, Any]) -> list[dict[str, Any]]:
    if not summary.get("total_routes") or not summary.get("routes_without_caller_auth_observed"):
        return []
    provider_count = len(summary.get("provider_dispatch_routes") or [])
    resource_count = len(summary.get("resource_or_persistence_routes") or [])
    return [
        {
            "id": "SYSRT-20260905-022",
            "source_case": "http_route_map.json",
            "title": "HTTP route census finds no route-local caller-auth witness across provider and resource-sensitive endpoints.",
            "category": "network entrypoint authorization",
            "severity": "high" if provider_count else "medium",
            "confidence": "medium",
            "affected_source_anchors": "; ".join(summary.get("source_files") or []),
            "attack_prerequisites": "Pinned tracked-file HTTP route scan; no live provider or external service.",
            "violated_obligation": "Network and downstream-bypass entrypoints need explicit authentication, authorization, request-limit and recovery witnesses before internet exposure.",
            "expected_behavior": "Every provider/resource/controller route carries an observed route-local authz or documented internal-only boundary plus byte-limit/recovery evidence.",
            "actual_behavior": (
                f"{summary['routes_without_caller_auth_observed']} of "
                f"{summary['total_routes']} mapped routes have no route-local "
                f"caller-auth token in the source scan; {provider_count} route(s) "
                f"dispatch to providers and {resource_count} route(s) touch resource "
                "or persistence-sensitive paths."
            ),
            "reproduction_command": "python -B -m anomalon.omega_engine.operations.use_cases.verification.system_red_team.publish --source-root . --evidence-root <external-evidence-dir> --report-root _intelligence/red_team/system_20260905",
            "recovery_outcome": "UNVERIFIED",
            "evidence": {
                "total_routes": summary.get("total_routes"),
                "by_surface": summary.get("by_surface"),
                "by_request_limit": summary.get("by_request_limit"),
                "routes_without_caller_auth_observed": summary.get(
                    "routes_without_caller_auth_observed"
                ),
                "provider_dispatch_route_count": provider_count,
                "resource_or_persistence_route_count": resource_count,
            },
            "proposed_repair": "For each mapped route, either bind an authz/internal-only contract and route-local enforcement or remove provider/resource dispatch from the network path.",
            "owning_component": "frontend/server/operations/oewas",
            "regression_acceptance": "The route map shows provider/resource-sensitive routes with explicit authz/internal-only evidence, byte-limit class, positive control, hostile bypass reproducer, and recovery receipt.",
            "authority_effect": AUTHORITY_EFFECT,
        }
    ]


def recovery_summary(attacks: dict[str, Any], node: dict[str, Any]) -> dict[str, Any]:
    cases = [
        {"receipt": "python_attacks_before", **case}
        for case in attacks.get("cases", [])
    ] + [
        {"receipt": "node_attacks_before", **case}
        for case in node.get("cases", [])
    ]
    counts: dict[str, dict[str, int]] = {
        "execution_status": {},
        "security_status": {},
        "positive_control": {},
        "recovery_status": {},
    }
    for case in cases:
        for field, bucket in counts.items():
            value = str(case.get(field) or "UNVERIFIED")
            bucket[value] = bucket.get(value, 0) + 1
    return {
        "schema": "omega.system-red-team.recovery-summary.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "total_attack_cases": len(cases),
        "counts": {field: dict(sorted(values.items())) for field, values in counts.items()},
        "missing_positive_control": [
            case for case in cases if case.get("positive_control") != "PASS"
        ],
        "missing_recovery_observation": [
            case for case in cases if case.get("recovery_status") != "PASS"
        ],
        "security_failures_with_recovery": [
            case
            for case in cases
            if case.get("security_status") == "FAIL"
            and case.get("positive_control") == "PASS"
            and case.get("recovery_status") == "PASS"
        ],
        "nonclaim": (
            "A recovery PASS means only that the bounded follow-up probe behaved "
            "as expected after the hostile case; it is not service-wide recovery "
            "or internet-scale resource evidence."
        ),
    }


def recovery_findings(summary: dict[str, Any]) -> list[dict[str, Any]]:
    missing = {
        case.get("id"): case
        for case in summary.get("missing_positive_control", [])
        + summary.get("missing_recovery_observation", [])
    }
    oewas_case = missing.get("RT-OEWAS-002")
    if not oewas_case:
        return []
    return [
        {
            "id": "SYSRT-20260905-023",
            "source_case": "RT-OEWAS-002",
            "title": "OEWAS actor-license refusal lacks a licensed-success positive and recovery witness.",
            "category": "runtime licensing evidence",
            "severity": "high",
            "confidence": "high",
            "affected_source_anchors": "anomalon/omega_engine/operads/infrastructure/operad/higher_operad_adapter.py; anomalon/omega_engine/operads/application/commands/compile_licensed_term.py",
            "attack_prerequisites": "Loopback-only deterministic OEWAS API/container probe; no live provider or external service.",
            "violated_obligation": "Runtime actor licensing needs independent refusal and licensed-success witnesses; static import-boundary checks do not prove runtime authorization.",
            "expected_behavior": "Forged actor identities refuse, and an explicitly licensed fixture actor succeeds and recovers after a refusal without state contamination.",
            "actual_behavior": "The probe proved fail-closed refusal for forged names, but the positive licensed-success path and recovery observation remain UNVERIFIED.",
            "reproduction_command": "python -B -m anomalon.omega_engine.operations.use_cases.verification.system_red_team.run_attacks --root . --output <external-dir>",
            "recovery_outcome": oewas_case.get("recovery_status", "UNVERIFIED"),
            "evidence": oewas_case,
            "proposed_repair": "Add a checked-in licensed fixture actor/operation witness and prove success, forged refusal, revoked-license refusal, and post-refusal recovery through the same runtime boundary.",
            "owning_component": "anomalon/omega_engine/operads/OEWAS-runtime-licensing",
            "regression_acceptance": "RT-OEWAS-002 reports positive_control=PASS and recovery_status=PASS while forged/revoked actors still refuse with stable codes.",
            "authority_effect": AUTHORITY_EFFECT,
        }
    ]


def _rust_bucket(path: str) -> str:
    if path.startswith("omega_engine/crates_rs/"):
        return "canonical_crates_rs"
    if path.startswith("omega_engine/crates/"):
        return "legacy_omega_engine_crates"
    return "external_rust_outside_crates_rs"


def rust_surface_summary(source_root: Path, report_root: Path) -> dict[str, Any]:
    rows = inventory_file_rows(report_root)
    rust_rows = [
        row for row in rows if str(row.get("path") or "").endswith(".rs")
    ]
    by_bucket: dict[str, int] = {}
    samples: dict[str, list[str]] = {}
    for row in rust_rows:
        path = str(row.get("path") or "")
        bucket = _rust_bucket(path)
        by_bucket[bucket] = by_bucket.get(bucket, 0) + 1
        samples.setdefault(bucket, [])
        if len(samples[bucket]) < 12:
            samples[bucket].append(path)

    workspace_manifest_path = source_root / "omega_engine" / "crates_rs" / "Cargo.toml"
    members: list[dict[str, Any]] = []
    if workspace_manifest_path.is_file():
        workspace = tomllib.loads(workspace_manifest_path.read_text(encoding="utf-8"))
        for member in workspace.get("workspace", {}).get("members", []):
            manifest_path = source_root / "omega_engine" / "crates_rs" / member / "Cargo.toml"
            package_name = "UNVERIFIED"
            if manifest_path.is_file():
                manifest = tomllib.loads(manifest_path.read_text(encoding="utf-8"))
                package_name = str(manifest.get("package", {}).get("name") or "UNVERIFIED")
            members.append(
                {
                    "member": member,
                    "package_name": package_name,
                    "omega_prefix": package_name.startswith("omega_"),
                }
            )
    non_omega_members = [
        member for member in members if not member.get("omega_prefix")
    ]
    external_prefixes: dict[str, int] = {}
    for row in rust_rows:
        path = str(row.get("path") or "")
        if _rust_bucket(path) != "external_rust_outside_crates_rs":
            continue
        parts = path.split("/")
        prefix = "/".join(parts[:3]) if len(parts) >= 3 else path
        external_prefixes[prefix] = external_prefixes.get(prefix, 0) + 1
    return {
        "schema": "omega.system-red-team.rust-surface-summary.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "tracked_rust_sources": len(rust_rows),
        "by_bucket": dict(sorted(by_bucket.items())),
        "workspace_member_count": len(members),
        "workspace_members": members,
        "non_omega_workspace_members": non_omega_members,
        "external_rust_prefixes": dict(sorted(external_prefixes.items())),
        "samples": {key: sorted(value) for key, value in sorted(samples.items())},
        "nonclaim": (
            "This is a tracked-file and Cargo-manifest census. It does not prove "
            "contract coverage, build success, or accepted disposition."
        ),
    }


def rust_surface_findings(summary: dict[str, Any]) -> list[dict[str, Any]]:
    external_count = summary.get("by_bucket", {}).get("external_rust_outside_crates_rs", 0)
    non_omega = summary.get("non_omega_workspace_members") or []
    if not external_count and not non_omega:
        return []
    non_omega_names = ", ".join(
        member.get("package_name", "UNVERIFIED") for member in non_omega
    )
    return [
        {
            "id": "SYSRT-20260905-024",
            "source_case": "rust_surface_summary.json",
            "title": "Rust surface still has external source files and non-omega workspace package names needing explicit disposition.",
            "category": "rust migration and naming",
            "severity": "high",
            "confidence": "high",
            "affected_source_anchors": "omega_engine/crates_rs/Cargo.toml; _ooutwire/**.rs; omega_engine/crates_rs/constants/**; omega_engine/crates_rs/omega_linear_algebra/**",
            "attack_prerequisites": "Pinned Git-object inventory and local Cargo workspace manifest scan; no Cargo rebuild required.",
            "violated_obligation": "Canonical Rust code should live under the reviewed crates_rs workspace with enforced contracts and standardized omega_<capability> naming, while external Rust carries explicit retained/generated/historical disposition.",
            "expected_behavior": "All live Rust sources are either canonical workspace members with accepted package names and contracts, or have explicit non-live/generated/reference dispositions.",
            "actual_behavior": (
                f"{external_count} tracked Rust source files are outside "
                "omega_engine/crates_rs, and non-omega workspace package names "
                f"remain: {non_omega_names or 'none'}."
            ),
            "reproduction_command": "python -B -m anomalon.omega_engine.operations.use_cases.verification.system_red_team.publish --source-root . --evidence-root <external-evidence-dir> --report-root _intelligence/red_team/system_20260905",
            "recovery_outcome": "UNVERIFIED",
            "evidence": {
                "tracked_rust_sources": summary.get("tracked_rust_sources"),
                "by_bucket": summary.get("by_bucket"),
                "workspace_member_count": summary.get("workspace_member_count"),
                "non_omega_workspace_members": non_omega,
                "external_rust_prefixes": summary.get("external_rust_prefixes"),
            },
            "proposed_repair": "Add a migration ledger for every external Rust source and rename or explicitly grandfather non-omega workspace package names with contract and build evidence.",
            "owning_component": "omega_engine/crates_rs/rust-migration",
            "regression_acceptance": "The Rust surface summary has zero live external Rust without disposition and no non-omega package name unless a governed historical/wire identity exemption is recorded.",
            "authority_effect": AUTHORITY_EFFECT,
        }
    ]


def skill_host_surface_summary(report_root: Path) -> dict[str, Any]:
    rows = inventory_file_rows(report_root)
    hosts = (".agents", ".codex", ".claude")
    groups: dict[str, dict[str, dict[str, dict[str, Any]]]] = {
        "agents": {},
        "skills": {},
    }
    host_counts: dict[str, dict[str, int]] = {
        host: {"agents": 0, "skills": 0} for host in hosts
    }
    for row in rows:
        path = str(row.get("path") or "")
        match = re.match(
            r"^(\.(?:agents|codex|claude))/(skills|agents)/([^/]+)(?:/SKILL\.md|\.md)$",
            path,
        )
        if not match:
            continue
        host, kind, name = match.groups()
        host_counts[host][kind] += 1
        groups[kind].setdefault(name, {})[host] = {
            "path": path,
            "blob_oid": row.get("blob_oid"),
            "sha256": row.get("sha256"),
            "byte_count": row.get("byte_count"),
        }
    parity: dict[str, Any] = {}
    for kind, items in groups.items():
        missing = []
        drift = []
        for name, host_map in sorted(items.items()):
            absent = sorted(set(hosts) - set(host_map))
            if absent:
                missing.append({"name": name, "missing_hosts": absent})
            hashes = {item.get("sha256") for item in host_map.values()}
            if len(hashes) > 1:
                drift.append(
                    {
                        "name": name,
                        "host_hashes": {
                            host: host_map[host]["sha256"]
                            for host in sorted(host_map)
                        },
                    }
                )
        parity[kind] = {
            "logical_items": len(items),
            "missing_mirrors": missing,
            "hash_drift": drift,
        }
    return {
        "schema": "omega.system-red-team.skill-host-surface-summary.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "hosts": list(hosts),
        "host_counts": host_counts,
        "parity": parity,
        "related_open_finding": "SYSRT-20260905-018",
        "nonclaim": (
            "This summary covers mirrored agent and SKILL.md source bytes only. "
            "It does not certify generated projections, migration manifests, "
            "runtime source selection, or operation licensing."
        ),
    }



