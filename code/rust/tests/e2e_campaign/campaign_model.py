"""Shared workspace/package/profile representation for PR #493 E2E campaign checks.

Owns canonical package identity (reading actual [package].name from Cargo.toml),
plan-to-manifest aliases, complete workspace dependency graph discovery, and
Cargo command planning across test_tier1_tier2.py and runner.py.

AuthorityEffect: None.
"""

from __future__ import annotations

import collections
import tomllib
from dataclasses import dataclass
from pathlib import Path
from typing import Any

VALID_PROFILES = ("m1_m4", "full")

TIER_ORDER = {
    "L0_core_utils": 0,
    "L1_linalg_and_arithmetic": 1,
    "L2_algebra_categories_and_core": 2,
    "L3_hott_homology_higher_cat": 3,
    "L4_geometry_fermions_gr_solvers": 4,
    "L5_quantum_and_qed": 5,
    "L6_wdp_runtime_and_mub": 6,
    "L7_integration_and_replay_tests": 7,
}

M1_M4_DEFERRED_PACKAGES = frozenset({
    "omega_qed",
    "engine_wdp",
    "engine_lifts",
    "engine_pipelines",
    "engine_runtime",
    "engine_state",
    "engine_symbol_host_runtime",
    "omega_mub",
})

M1_M4_DEFERRED_MANIFEST_PATHS = (
    "sciences/physics/quantum_physics/electrodynamics/Cargo.toml",
    "wdp_engine/Cargo.toml",
    "runtime/state/Cargo.toml",
    "sciences/physics/quantum_physics/mub/Cargo.toml",
)

M1_M4_PACKAGE_NAME_ALIASES = {
    "three_role_gate": "tfqm_three_role_gate",
    "engine_integration_tests": "tfqm_engine_integration_tests",
}

NON_PLAN_MEMBER_SPECS: dict[str, tuple[str, str]] = {
    "tests/e2e_campaign": ("L7_integration_and_replay_tests", "campaign_harness"),
    "src/tfqm_import": ("L6_wdp_runtime_and_mub", "deferred_m5_m6_umbrella"),
}


class CommandPlanError(RuntimeError):
    """Raised when Cargo command planning encounters a missing or invalid manifest."""


@dataclass(frozen=True)
class PackageRecord:
    plan_package: str | None
    manifest_package: str
    rel_dir: str
    manifest_path: Path
    tier: str
    classification: str
    is_workspace_member: bool
    is_standalone: bool


@dataclass(frozen=True)
class CommandSpec:
    name: str
    cmd: list[str]
    command_kind: str  # "test" | "check" | "build"
    min_expected_tests: int | None
    canonical_package: str


@dataclass(frozen=True)
class WorkspaceModel:
    profile: str
    rust_root: Path
    root_manifest: Path
    packages_by_name: dict[str, PackageRecord]
    packages_by_rel_dir: dict[str, PackageRecord]
    plan_to_manifest_pkg: dict[str, str]
    active_tiers: dict[str, int]
    edges: dict[str, set[str]]
    unknown_local_path_deps: list[tuple[str, str, str]]
    unclassified_members: list[str]
    missing_plan_manifests: list[tuple[str, str]]
    deferred_packages: list[str]
    workspace_members: list[str]


def _load_toml(path: Path) -> dict[str, Any]:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM present in {path}")
    return tomllib.loads(raw.decode("utf-8", errors="strict"))


def _rel_posix(path: Path, root: Path) -> str | None:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return None


def _expand_workspace_members(rust_root: Path, member_specs: list[str]) -> tuple[list[str], list[str]]:
    expanded: list[str] = []
    seen: set[str] = set()
    missing_explicit: list[str] = []
    for spec in member_specs:
        if "*" in spec or "?" in spec:
            for p in sorted(rust_root.glob(spec)):
                if p.is_dir() and (p / "Cargo.toml").is_file():
                    rel = p.relative_to(rust_root).as_posix()
                    if rel not in seen:
                        seen.add(rel)
                        expanded.append(rel)
        else:
            norm = spec.rstrip("/")
            if (rust_root / norm / "Cargo.toml").is_file():
                if norm not in seen:
                    seen.add(norm)
                    expanded.append(norm)
            else:
                missing_explicit.append(norm)
    return expanded, missing_explicit


def _resolve_manifest_edges(
    record: PackageRecord,
    rust_root: Path,
    workspace_deps: dict[str, Any],
    manifest_pkg_by_rel_dir: dict[str, str],
    name_map: dict[str, str],
) -> tuple[set[str], list[tuple[str, str, str]]]:
    data = _load_toml(record.manifest_path)
    deps: set[str] = set()
    unknown_paths: list[tuple[str, str, str]] = []

    def _inspect_table(sec: Any) -> None:
        if not isinstance(sec, dict):
            return
        for alias, spec in sec.items():
            resolved_pkg: str | None = None
            raw_path: str | None = None
            explicit_pkg: str | None = None
            if isinstance(spec, dict):
                raw_path = spec.get("path")
                explicit_pkg = spec.get("package")
                if raw_path is None and spec.get("workspace") is True and alias in workspace_deps:
                    ws = workspace_deps[alias]
                    if isinstance(ws, dict):
                        raw_path = ws.get("path")
                        if explicit_pkg is None:
                            explicit_pkg = ws.get("package")
                        if raw_path is not None:
                            dep_dir = (rust_root / raw_path).resolve()
                            rel_dir = _rel_posix(dep_dir, rust_root)
                            target_mf = dep_dir / "Cargo.toml"
                            if not target_mf.is_file() or rel_dir is None:
                                unknown_paths.append((record.manifest_package, alias, str(raw_path)))
                                continue
                            real_pkg = manifest_pkg_by_rel_dir.get(rel_dir)
                            if real_pkg is None:
                                real_pkg = _load_toml(target_mf).get("package", {}).get("name")
                            resolved_pkg = real_pkg or explicit_pkg or alias
                            deps.add(name_map.get(resolved_pkg, resolved_pkg))
                            continue

            if raw_path is not None:
                dep_dir = (record.manifest_path.parent / raw_path).resolve()
                rel_dir = _rel_posix(dep_dir, rust_root)
                target_mf = dep_dir / "Cargo.toml"
                if not target_mf.is_file() or rel_dir is None:
                    unknown_paths.append((record.manifest_package, alias, str(raw_path)))
                    continue
                real_pkg = manifest_pkg_by_rel_dir.get(rel_dir)
                if real_pkg is None:
                    real_pkg = _load_toml(target_mf).get("package", {}).get("name")
                resolved_pkg = real_pkg or explicit_pkg or alias
                if resolved_pkg not in name_map:
                    unknown_paths.append((record.manifest_package, alias, str(raw_path)))
                else:
                    deps.add(name_map[resolved_pkg])
                continue

            if explicit_pkg and explicit_pkg in name_map:
                deps.add(name_map[explicit_pkg])
            elif alias in name_map:
                deps.add(name_map[alias])

    for sec_name in ("dependencies", "build-dependencies", "dev-dependencies"):
        _inspect_table(data.get(sec_name))

    target_tbl = data.get("target", {})
    if isinstance(target_tbl, dict):
        for cfg_spec in target_tbl.values():
            if not isinstance(cfg_spec, dict):
                continue
            for sec_name in ("dependencies", "build-dependencies", "dev-dependencies"):
                _inspect_table(cfg_spec.get(sec_name))

    return deps, unknown_paths


def discover_workspace_model(
    rust_root: Path,
    plan: dict[str, Any],
    *,
    profile: str = "m1_m4",
) -> WorkspaceModel:
    if profile not in VALID_PROFILES:
        raise ValueError(f"Unsupported profile {profile!r}")
    root_manifest = rust_root / "Cargo.toml"
    root_toml = _load_toml(root_manifest)
    ws = root_toml.get("workspace", {})
    ws_deps = ws.get("dependencies", {})
    raw_members = list(ws.get("members", []))

    expanded_members, missing_members = _expand_workspace_members(rust_root, raw_members)
    member_set = set(expanded_members)

    plan_layers = list(plan.get("workspace_layers", []))
    plan_by_rel_dir = {item["target_path"]: item for item in plan_layers}

    packages_by_name: dict[str, PackageRecord] = {}
    packages_by_rel_dir: dict[str, PackageRecord] = {}
    manifest_pkg_by_rel_dir: dict[str, str] = {}
    plan_to_manifest_pkg: dict[str, str] = {}
    unclassified_members = list(missing_members)
    missing_plan_manifests: list[tuple[str, str]] = []
    deferred_packages: list[str] = []

    def _register(rec: PackageRecord) -> None:
        packages_by_name[rec.manifest_package] = rec
        packages_by_rel_dir[rec.rel_dir] = rec
        manifest_pkg_by_rel_dir[rec.rel_dir] = rec.manifest_package
        if rec.plan_package:
            plan_to_manifest_pkg[rec.plan_package] = rec.manifest_package

    # 1. All expanded root workspace members
    for rel_dir in expanded_members:
        mf = rust_root / rel_dir / "Cargo.toml"
        data = _load_toml(mf)
        manifest_pkg = str(data.get("package", {}).get("name", ""))
        plan_item = plan_by_rel_dir.get(rel_dir)
        if plan_item is not None:
            tier = plan_item["tier"]
            plan_pkg = plan_item["package"]
            classification = "standalone_l7" if tier == "L7_integration_and_replay_tests" else "migrated_member"
            _register(
                PackageRecord(
                    plan_package=plan_pkg,
                    manifest_package=manifest_pkg,
                    rel_dir=rel_dir,
                    manifest_path=mf,
                    tier=tier,
                    classification=classification,
                    is_workspace_member=True,
                    is_standalone=False,
                )
            )
        elif rel_dir in NON_PLAN_MEMBER_SPECS:
            tier, classification = NON_PLAN_MEMBER_SPECS[rel_dir]
            _register(
                PackageRecord(
                    plan_package=None,
                    manifest_package=manifest_pkg,
                    rel_dir=rel_dir,
                    manifest_path=mf,
                    tier=tier,
                    classification=classification,
                    is_workspace_member=True,
                    is_standalone=False,
                )
            )
        else:
            unclassified_members.append(rel_dir)
            _register(
                PackageRecord(
                    plan_package=None,
                    manifest_package=manifest_pkg,
                    rel_dir=rel_dir,
                    manifest_path=mf,
                    tier="L7_integration_and_replay_tests",
                    classification="unclassified",
                    is_workspace_member=True,
                    is_standalone=False,
                )
            )

    # 2. Standalone / non-member plan entries + deferred tracking
    for item in plan_layers:
        rel_dir = item["target_path"]
        plan_pkg = item["package"]
        tier = item["tier"]
        if rel_dir in packages_by_rel_dir:
            continue
        mf = rust_root / rel_dir / "Cargo.toml"
        if mf.is_file():
            data = _load_toml(mf)
            manifest_pkg = str(data.get("package", {}).get("name", ""))
            is_standalone = "workspace" in data
            classification = "standalone_l7" if tier == "L7_integration_and_replay_tests" else "migrated_standalone"
            _register(
                PackageRecord(
                    plan_package=plan_pkg,
                    manifest_package=manifest_pkg,
                    rel_dir=rel_dir,
                    manifest_path=mf,
                    tier=tier,
                    classification=classification,
                    is_workspace_member=(rel_dir in member_set),
                    is_standalone=is_standalone,
                )
            )
        elif profile == "m1_m4" and plan_pkg in M1_M4_DEFERRED_PACKAGES:
            deferred_packages.append(plan_pkg)
        else:
            missing_plan_manifests.append((plan_pkg, rel_dir))

    # Build lookup map including aliases so edges normalize cleanly.
    name_map: dict[str, str] = {pkg: pkg for pkg in packages_by_name}
    for alias, canon in plan_to_manifest_pkg.items():
        name_map[alias] = canon
    for alias, canon in M1_M4_PACKAGE_NAME_ALIASES.items():
        if canon in packages_by_name:
            name_map[alias] = canon

    active_records = [
        rec
        for rec in packages_by_name.values()
        if not (profile == "m1_m4" and rec.classification == "deferred_m5_m6_umbrella")
    ]
    active_tiers = {rec.manifest_package: TIER_ORDER[rec.tier] for rec in active_records}
    edges: dict[str, set[str]] = {}
    unknown_local_path_deps: list[tuple[str, str, str]] = []
    for rec in active_records:
        deps, bad_paths = _resolve_manifest_edges(
            rec, rust_root, ws_deps, manifest_pkg_by_rel_dir, name_map
        )
        edges[rec.manifest_package] = {d for d in deps if d in active_tiers}
        unknown_local_path_deps.extend(bad_paths)

    return WorkspaceModel(
        profile=profile,
        rust_root=rust_root,
        root_manifest=root_manifest,
        packages_by_name=packages_by_name,
        packages_by_rel_dir=packages_by_rel_dir,
        plan_to_manifest_pkg=plan_to_manifest_pkg,
        active_tiers=active_tiers,
        edges=edges,
        unknown_local_path_deps=unknown_local_path_deps,
        unclassified_members=unclassified_members,
        missing_plan_manifests=missing_plan_manifests,
        deferred_packages=sorted(deferred_packages),
        workspace_members=expanded_members,
    )


def run_kahn_dag(
    crate_tiers: dict[str, int],
    edges: dict[str, set[str]],
) -> tuple[list[str], list[tuple[str, str]], list[tuple[str, str]]]:
    """Run Kahn topological sort on dependency edges pkg -> dep."""
    upward: list[tuple[str, str]] = []
    indegree: dict[str, int] = {pkg: 0 for pkg in crate_tiers}
    adj: dict[str, list[str]] = {pkg: [] for pkg in crate_tiers}

    for pkg, deps in sorted(edges.items()):
        for dep in sorted(deps):
            if dep not in crate_tiers:
                continue
            if crate_tiers[dep] > crate_tiers[pkg]:
                upward.append((pkg, dep))
            adj[dep].append(pkg)
            indegree[pkg] += 1

    queue = collections.deque(sorted(pkg for pkg, deg in indegree.items() if deg == 0))
    visited: list[str] = []
    while queue:
        node = queue.popleft()
        visited.append(node)
        for nxt in adj[node]:
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                queue.append(nxt)

    remaining = {pkg for pkg, deg in indegree.items() if deg > 0}
    cycle_edges: list[tuple[str, str]] = []
    for pkg in sorted(remaining):
        for dep in sorted(edges.get(pkg, ())):
            if dep in remaining:
                cycle_edges.append((pkg, dep))
    return visited, cycle_edges, upward


def plan_crate_cargo_commands(
    rust_root: Path,
    root_manifest: Path,
    item: dict[str, Any],
    *,
    ws_model: WorkspaceModel | None = None,
) -> list[CommandSpec]:
    """Build exact Cargo commands using declared [package].name from Cargo.toml."""
    plan_pkg = item["package"]
    tier_name = item["tier"]
    crate_dir = rust_root / item["target_path"]
    crate_mf = crate_dir / "Cargo.toml"
    if not crate_mf.is_file():
        raise CommandPlanError(f"Missing Cargo.toml for {plan_pkg!r} at {crate_mf}")

    crate_toml = _load_toml(crate_mf)
    actual_pkg = crate_toml.get("package", {}).get("name")
    if not isinstance(actual_pkg, str) or not actual_pkg:
        raise CommandPlanError(f"Manifest {crate_mf} missing [package].name")

    expected_alias = M1_M4_PACKAGE_NAME_ALIASES.get(plan_pkg, plan_pkg)
    if actual_pkg not in (plan_pkg, expected_alias):
        raise CommandPlanError(
            f"Manifest package name mismatch at {crate_mf}: declared {actual_pkg!r}, expected {plan_pkg!r} or {expected_alias!r}"
        )
    if ws_model is not None and actual_pkg in ws_model.packages_by_name:
        rec = ws_model.packages_by_name[actual_pkg]
        if rec.manifest_path.resolve() != crate_mf.resolve():
            raise CommandPlanError(
                f"Manifest path mismatch for {actual_pkg!r}: {rec.manifest_path} vs {crate_mf}"
            )

    is_standalone = "workspace" in crate_toml
    has_lib = (
        ("lib" in crate_toml)
        or (crate_dir / "." / "lib.rs").is_file()
        or (crate_dir / "lib.rs").is_file()
    )
    autotests_enabled = crate_toml.get("package", {}).get("autotests", True)
    has_tests = bool(crate_toml.get("test")) or (
        autotests_enabled
        and (crate_dir / "tests").is_dir()
        and any((crate_dir / "tests").glob("*.rs"))
    )
    bins = crate_toml.get("bin", [])
    device_only_bin = (
        not has_lib
        and not has_tests
        and bool(bins)
        and all(
            b.get("test") is False and bool(b.get("required-features"))
            for b in bins
            if isinstance(b, dict)
        )
    )

    if device_only_bin:
        if is_standalone:
            return [
                CommandSpec(
                    name=f"tier4_{tier_name}_{actual_pkg}_host_check",
                    cmd=["cargo", "check", "--offline", "-j", "1", "--manifest-path", str(crate_mf)],
                    command_kind="check",
                    min_expected_tests=None,
                    canonical_package=actual_pkg,
                )
            ]
        return [
            CommandSpec(
                name=f"tier4_{tier_name}_{actual_pkg}_host_check",
                cmd=["cargo", "check", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "-p", actual_pkg],
                command_kind="check",
                min_expected_tests=None,
                canonical_package=actual_pkg,
            )
        ]

    if is_standalone:
        return [
            CommandSpec(
                name=f"tier4_{tier_name}_{actual_pkg}_check",
                cmd=["cargo", "check", "--offline", "-j", "1", "--manifest-path", str(crate_mf), "--all-targets"],
                command_kind="check",
                min_expected_tests=None,
                canonical_package=actual_pkg,
            ),
            CommandSpec(
                name=f"tier4_{tier_name}_{actual_pkg}",
                cmd=["cargo", "test", "--offline", "-j", "1", "--manifest-path", str(crate_mf)],
                command_kind="test",
                min_expected_tests=None,
                canonical_package=actual_pkg,
            ),
        ]

    if actual_pkg == "omega_codex_kernels":
        return [
            CommandSpec(
                name=f"tier4_{tier_name}_{actual_pkg}",
                cmd=["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "-p", actual_pkg, "--lib"],
                command_kind="test",
                min_expected_tests=1,
                canonical_package=actual_pkg,
            )
        ]

    if has_lib and has_tests:
        return [
            CommandSpec(
                name=f"tier4_{tier_name}_{actual_pkg}",
                cmd=["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "-p", actual_pkg, "--lib", "--tests"],
                command_kind="test",
                min_expected_tests=None,
                canonical_package=actual_pkg,
            )
        ]
    if has_lib:
        return [
            CommandSpec(
                name=f"tier4_{tier_name}_{actual_pkg}",
                cmd=["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "-p", actual_pkg, "--lib"],
                command_kind="test",
                min_expected_tests=None,
                canonical_package=actual_pkg,
            )
        ]
    return [
        CommandSpec(
            name=f"tier4_{tier_name}_{actual_pkg}",
            cmd=["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "-p", actual_pkg],
            command_kind="test",
            min_expected_tests=None,
            canonical_package=actual_pkg,
        )
    ]
