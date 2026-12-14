#!/usr/bin/env python3
"""Fast pull-request gate: checks only what the change touches.

AuthorityEffect: None.

The gate reads the files a branch changes against its base and runs these
checks on them:

1. ``syntax``: every changed Python file compiles.
2. ``ruff``: ruff's correctness rules (E9, F63, F7, F82) pass on the changed
   Python files. Style is left to pre-commit.
3. ``line-endings``: no changed Python or Rust file is a whole-file
   whitespace rewrite (the check formerly in ``symbol-game-pr.yml``).
4. ``tests``: the test files the change touches, plus every tracked
   ``test_<stem>.py`` whose stem names a changed module, pass.
5. ``rule-gate``: when the change touches a host rule tree, the rule
   register or the gate itself, ``rule_gate`` passes (register, load scope
   and always-loaded budget). Otherwise it is ``NOT_CHECKED``.
6. ``op-inventory``: when the change touches the operad v2 op inventory, the
   v1 signature or the checker, ``op_inventory`` passes (typed wiring,
   refinement of the coarse op, anti-op slots, code bindings). Otherwise it
   is ``NOT_CHECKED``.
7. ``skill-listing``: when the change touches a host ``SKILL.md``, the
   generated skill catalogs or the checker, ``skill_listing`` passes (each
   model-listed description is one line within its byte cap, the summed
   listing is within budget, and the catalogs match a fresh compile).
   Otherwise it is ``NOT_CHECKED``.
8. ``dual-text-parity``: retired on 2026-11-17. The curriculum notebooks and
   concepts it read moved to ``omega_codex/education/9_omega_engine_documentation``;
   anomalon holds none, so there is no input left for it here.
9. ``f64-contract``: always. ``f64_contract_gate`` finds no float use in
   tracked Rust beyond ``f64_contract.json``, no stale legacy debt, and no
   widening of the contract since the base (sealed widening is Jeremy's).
10. ``language-census``: always. The Rust ``omega_language_census`` binary
    counts live Python against ``language_census_manifest.json``: live Python
    stays within ``python_live_max``, the budget is not raised since the base,
    and the exclusion rules are not widened (both are Jeremy's).
11. ``evidence-gate``: when the change touches the observation-cost pilot's
    evidence spec, manifest, contracts or Rust sources, or the gate itself,
    the Rust ``evidence_gate check`` passes (EC-16b): every recorded digest
    matches the tree, and no evidence is MISSING, STALE or FAILED. OWED
    evidence is reported, not refused. Otherwise it is ``NOT_CHECKED``.
12. ``web-deps`` and ``web`` (production lane P1): when the change touches
    ``anomalon_web``, a file it imports, a file its tests read, or this gate,
    ``web_dependencies.json`` must match a fresh computation of those
    dependencies, and the product checks pass (Next type generation, tsc,
    lint, ``node --test``, hub validation, byte-identical hub rebuild). See
    ``web_gate.py``. ``--no-web`` leaves them to the CI web job;
    ``--web-only`` runs just them; ``--write-web-deps`` regenerates the
    manifest. Otherwise they are ``NOT_CHECKED``.
13. ``provider-channel``: always (wo_004). ``provider_channel_gate`` counts
    provider SDK imports, stdlib HTTP imports and provider hosts in every
    tracked Python file against ``provider_channel_contract.json``: no new
    channel, no stale pin, no widening of the contract since the base
    (widening is Jeremy's).
14. ``py-float-contract``: always (wo_010). ``py_float_contract_gate`` counts
    ``float`` annotations, ``float(...)`` calls and float literals in the
    non-test Python of Woland, the epistemic immune system, prompt
    civilization and cognitive operations against ``py_float_contract.json``:
    no new float, no stale debt, no widening of the contract since the base
    (sealed widening is Jeremy's). ``check_provider_channel`` stays.

``--release-candidate`` is the strict mode for a release commit (production
lane P3): a ``RED_ON_BASE`` test blocks instead of passing, the web checks run
whatever the diff, and the Playwright E2E suite runs against a production
build (``web-e2e``).

A selected test that the branch did not change and that also fails on the
base is reported as ``RED_ON_BASE`` and does not block. Every other failure
blocks. A selection larger than ``--max-test-files`` refuses the bounded lane;
CI routes it to integration, which runs the complete selection.

The full Windows suite runs only through ``release-verification.yml``.
``symbol-game-pr.yml`` is the bounded nightly tooling and census check.

Usage::

    python anomalon/omega_engine/operations/use_cases/cicd/pr_fast_gate.py --base origin/main
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

RUFF_RULES = "E9,F63,F7,F82"
REWRITE_SUFFIXES = (".py", ".rs")
TEST_TIMEOUT_SECONDS = 300
DEFAULT_MAX_TEST_FILES = 40
DEFAULT_WORKERS = 2 if sys.platform == "win32" else 4
PROVIDER_CONSUMER_TESTS = (
    "omega_engine_woland/tests/research/test_provider_ingress.py",
    "omega_engine_woland/tests/research/test_provider_json_ingress.py",
    "omega_engine_woland/tests/research/test_oears_host_s2_providers.py",
    "omega_engine_woland/tests/research/test_stage_route_binding.py",
    "omega_engine_woland/tests/research/test_module_identity.py",
    "omega_engine_woland/tests/test_graph_boundaries.py",
    "anomalon/omega_engine/pfp/tests/test_provider_dispatch_durability.py",
)


PROVIDER_TREE_PREFIXES = (
    "omega_engine_woland/domain/providers/",
    "omega_engine_woland/infrastructure/providers/",
    "omega_engine_woland/use_cases/providers/",
    "omega_engine_woland/tests/providers/",
    "omega_engine/crates_rs/omega_providers/",
)


def provider_contract_change(files: Sequence[str]) -> bool:
    return any(p.startswith(PROVIDER_TREE_PREFIXES + (
                             "omega_engine/crates_rs/omega_woland/src/providers/",
                             "omega_engine/crates_rs/tests/omega_woland/providers/",
                             "omega_engine_governance/domain/ingress/",
                             "anomalon/omega_engine/operations/domain/rop/",
                             "anomalon/omega_engine/os/adapters/rust_host/",
                             "anomalon/omega_engine/pfp/infrastructure/trace/"))
               or p == "omega_engine/crates_rs/omega_symbol_game/src/port_host.rs"
               or p in PROVIDER_CONSUMER_TESTS for p in files)
RULE_GATE_MODULE = "anomalon.omega_engine.operads.skill_operad.skill_compiler.rule_gate"
RULE_GATE_TRIGGER = re.compile(
    r"^(\.(agents|claude|codex)/(rules/|registry/|AGENTS\.md$)|AGENTS\.md$|GEMINI\.md$"
    r"|anomalon/omega_engine/operads/skill_operad/"
    r"(yaml/rules_registry\.yaml$|skill_compiler/rule_(gate|scope)\.py$))"
)
OP_INVENTORY_MODULE = (
    "anomalon.omega_engine.operads.skill_operad.skill_compiler.op_inventory"
)
OP_INVENTORY_TRIGGER = re.compile(
    r"^(\.agents/skill_operads/operad_signature\.json$"
    r"|anomalon/omega_engine/operads/skill_operad/"
    r"(yaml/op_inventory\.yaml$|json/operad_signature\.json$|skill_compiler/op_inventory\.py$"
    r"|domain/planar\.py$))"
)
SKILL_LISTING_MODULE = (
    "anomalon.omega_engine.operads.skill_operad.skill_compiler.skill_listing"
)
SKILL_LISTING_TRIGGER = re.compile(
    r"^(\.(agents|claude|codex)/skills/[^/]+/SKILL\.md$"
    r"|\.agents/skill_operads/(operad_signature|capability_catalog\.v1)\.json$"
    r"|anomalon/omega_engine/operads/(skill_operad/(json/(operad_signature|"
    r"capability_catalog\.v1)\.json$|skill_compiler/skill_listing\.py$)"
    r"|infrastructure/capability_catalog_compiler\.py$))"
)
EAGER_LOADING_MODULE = "anomalon.omega_engine.operations.use_cases.cicd.eager_loading_gate"
EAGER_LOADING_TRIGGER = re.compile(
    r"^(omega_engine_[a-z0-9_]+/.*__init__\.py$"
    r"|anomalon/omega_engine/operations/use_cases/cicd/eager_loading_gate\.py$)"
)
F64_CONTRACT_MODULE = "anomalon.omega_engine.operations.use_cases.cicd.f64_contract_gate"
PROVIDER_CHANNEL_MODULE = "anomalon.omega_engine.operations.use_cases.cicd.provider_channel_gate"
PY_FLOAT_CONTRACT_MODULE = "anomalon.omega_engine.operations.use_cases.cicd.py_float_contract_gate"
PFP_SOURCE_MODULE = "anomalon.omega_engine.operations.use_cases.cicd.pfp_source_gate"
#: The checkout that owns this module; the rule gate is imported from here, not from ``root``.
#: Found by walking up from this file, not by import: CI runs the gate as a plain script, so the
#: checkout is not on ``sys.path`` yet.
PACKAGE_ROOT = next(
    parent
    for parent in Path(__file__).resolve().parents
    if (parent / "anomalon/omega_engine/operations" / "__init__.py").is_file()
)


if str(PACKAGE_ROOT) not in sys.path:
    sys.path.insert(0, str(PACKAGE_ROOT))
from anomalon.omega_engine.operations.use_cases.cicd import web_gate  # noqa: E402


@dataclass
class CheckResult:
    name: str
    status: str  # PASS, FAIL or NOT_CHECKED
    details: list[str] = field(default_factory=list)


def _git(root: Path, *args: str) -> str:
    result = subprocess.run(
        ["git", *args], cwd=root, capture_output=True, text=True, check=False
    )
    if result.returncode != 0:
        raise SystemExit(f"git {' '.join(args)} failed: {result.stderr.strip()}")
    return result.stdout


def changed_files(root: Path, base: str) -> list[str]:
    """Files added, copied, modified or renamed since the merge base."""
    out = _git(root, "diff", "--name-only", "--diff-filter=ACMR", f"{base}...HEAD")
    return sorted(p for p in out.splitlines() if p and (root / p).is_file())


def deleted_files(root: Path, base: str) -> list[str]:
    """Files deleted since the merge base; a deleted rule or mirror still triggers the rule gate."""
    out = _git(root, "diff", "--name-only", "--diff-filter=D", f"{base}...HEAD")
    return sorted(p for p in out.splitlines() if p)


def affected_paths(root: Path, base: str) -> list[str]:
    """Both sides of renames, including deleted paths, without shell parsing."""
    names = _git(root, "diff", "--name-only", "--no-renames", "-z", f"{base}...HEAD")
    return sorted(set(filter(None, names.split("\0"))))


def is_test_file(path: str) -> bool:
    name = Path(path).name
    return name.endswith(".py") and (name.startswith("test_") or name.endswith("_test.py"))


def check_syntax(root: Path, files: Sequence[str]) -> CheckResult:
    failures = []
    for rel in files:
        source = (root / rel).read_bytes()
        try:
            compile(source, rel, "exec", dont_inherit=True)
        except SyntaxError as exc:
            failures.append(f"{rel}:{exc.lineno}: {exc.msg}")
    return CheckResult("syntax", "FAIL" if failures else "PASS", failures)


def check_ruff(root: Path, files: Sequence[str]) -> CheckResult:
    if not files:
        return CheckResult("ruff", "PASS")
    failures = []
    chunk_size = 50
    offset = 0
    while offset < len(files):
        chunk = files[offset : offset + chunk_size]
        offset += chunk_size
        result = subprocess.run(
            [
                sys.executable, "-m", "ruff", "check", "--isolated", "--no-cache",
                "--select", RUFF_RULES, "--output-format", "concise", *chunk,
            ],
            cwd=root, capture_output=True, text=True, check=False,
        )
        if result.returncode != 0:
            lines = (result.stdout + result.stderr).strip().splitlines()
            if "No module named ruff" in result.stderr:
                return CheckResult("ruff", "FAIL", ["ruff is not installed (pip install ruff)"])
            failures.extend(lines or [f"ruff exited {result.returncode} without diagnostics"])
    if failures:
        return CheckResult("ruff", "FAIL", failures)
    return CheckResult("ruff", "PASS")


def _module_gate(
    name: str, module: str, trigger: re.Pattern[str], root: Path, files: Sequence[str]
) -> CheckResult:
    """Run ``python -m module --repo-root root`` when ``files`` (changed or deleted) match.

    The module is imported from this checkout (``PACKAGE_ROOT``), so the check means the
    same thing for every ``root``, including one that is not a checkout at all.
    """
    if not any(trigger.match(rel) for rel in files):
        return CheckResult(name, "NOT_CHECKED", ["no input of this check changed"])
    env = dict(os.environ)
    env["PYTHONPATH"] = os.pathsep.join(
        p for p in (str(PACKAGE_ROOT), env.get("PYTHONPATH", "")) if p
    )
    try:
        result = subprocess.run(
            [sys.executable, "-m", module, "--repo-root", str(root)],
            cwd=root, env=env, capture_output=True, text=True, check=False,
            timeout=TEST_TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired:
        return CheckResult(name, "FAIL", [f"timed out after {TEST_TIMEOUT_SECONDS}s"])
    lines = (result.stdout + result.stderr).strip().splitlines()
    return CheckResult(name, "PASS" if result.returncode == 0 else "FAIL", lines[-20:])


def check_rule_gate(root: Path, files: Sequence[str]) -> CheckResult:
    """Rule register, load scope and always-loaded budget (``rule_gate``)."""
    return _module_gate("rule-gate", RULE_GATE_MODULE, RULE_GATE_TRIGGER, root, files)


def check_op_inventory(root: Path, files: Sequence[str]) -> CheckResult:
    """Operad v2 op inventory: typed wiring, refinement, anti-ops, bindings."""
    return _module_gate("op-inventory", OP_INVENTORY_MODULE, OP_INVENTORY_TRIGGER, root, files)


def check_skill_listing(root: Path, files: Sequence[str]) -> CheckResult:
    """Skill listing: description caps, listing budget, catalogs in step with SKILL.md."""
    return _module_gate(
        "skill-listing", SKILL_LISTING_MODULE, SKILL_LISTING_TRIGGER, root, files
    )



def check_eager_loading(root: Path, files: Sequence[str]) -> CheckResult:
    """PEP 562 lazy barrel __init__.py discipline and zero import-time heavy library loads."""
    return _module_gate(
        "eager-loading", EAGER_LOADING_MODULE, EAGER_LOADING_TRIGGER, root, files
    )


def check_f64_contract(root: Path, base: str) -> CheckResult:
    """No new float use in tracked Rust; the float contract only shrinks (``f64_contract_gate``)."""
    env = dict(os.environ)
    env["PYTHONPATH"] = os.pathsep.join(
        p for p in (str(PACKAGE_ROOT), env.get("PYTHONPATH", "")) if p
    )
    try:
        result = subprocess.run(
            [sys.executable, "-m", F64_CONTRACT_MODULE, "--repo-root", str(root), "--base", base],
            cwd=root, env=env, capture_output=True, text=True, check=False,
            timeout=TEST_TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired:
        return CheckResult("f64-contract", "FAIL", [f"timed out after {TEST_TIMEOUT_SECONDS}s"])
    lines = (result.stdout + result.stderr).strip().splitlines()
    return CheckResult("f64-contract", "PASS" if result.returncode == 0 else "FAIL", lines[-40:])


def check_provider_channel(root: Path, base: str) -> CheckResult:
    """No new direct provider channel in tracked Python; the contract only shrinks (``provider_channel_gate``)."""
    env = dict(os.environ)
    env["PYTHONPATH"] = os.pathsep.join(
        p for p in (str(PACKAGE_ROOT), env.get("PYTHONPATH", "")) if p
    )
    try:
        result = subprocess.run(
            [sys.executable, "-m", PROVIDER_CHANNEL_MODULE, "--repo-root", str(root), "--base", base],
            cwd=root, env=env, capture_output=True, text=True, check=False,
            timeout=TEST_TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired:
        return CheckResult("provider-channel", "FAIL", [f"timed out after {TEST_TIMEOUT_SECONDS}s"])
    lines = (result.stdout + result.stderr).strip().splitlines()
    return CheckResult("provider-channel", "PASS" if result.returncode == 0 else "FAIL", lines[-40:])


def check_py_float_contract(root: Path, base: str) -> CheckResult:
    """No new Python float in the four packages; the contract only shrinks (``py_float_contract_gate``)."""
    env = dict(os.environ)
    env["PYTHONPATH"] = os.pathsep.join(
        p for p in (str(PACKAGE_ROOT), env.get("PYTHONPATH", "")) if p
    )
    try:
        result = subprocess.run(
            [sys.executable, "-m", PY_FLOAT_CONTRACT_MODULE, "--repo-root", str(root), "--base", base],
            cwd=root, env=env, capture_output=True, text=True, check=False,
            timeout=TEST_TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired:
        return CheckResult("py-float-contract", "FAIL", [f"timed out after {TEST_TIMEOUT_SECONDS}s"])
    lines = (result.stdout + result.stderr).strip().splitlines()
    return CheckResult("py-float-contract", "PASS" if result.returncode == 0 else "FAIL", lines[-40:])


def check_pfp_source(root: Path, base: str) -> CheckResult:
    """Every file ported from PFP matches its recorded SHA-256 in SOURCE.json."""
    env = dict(os.environ)
    env["PYTHONPATH"] = os.pathsep.join(
        p for p in (str(PACKAGE_ROOT), env.get("PYTHONPATH", "")) if p
    )
    try:
        result = subprocess.run(
            [sys.executable, "-m", PFP_SOURCE_MODULE, "--repo-root", str(root), "--base", base],
            cwd=root, env=env, capture_output=True, text=True, check=False,
            timeout=TEST_TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired:
        return CheckResult("pfp-source", "FAIL", [f"timed out after {TEST_TIMEOUT_SECONDS}s"])
    lines = (result.stdout + result.stderr).strip().splitlines()
    return CheckResult("pfp-source", "PASS" if result.returncode == 0 else "FAIL", lines[-40:])


def _numstat_total(root: Path, base: str, rel: str, *flags: str) -> int:
    out = _git(root, "diff", "--numstat", *flags, f"{base}...HEAD", "--", rel)
    total = 0
    for line in out.splitlines():
        added, deleted = line.split("\t")[:2]
        if added != "-":
            total += int(added) + int(deleted)
    return total


def check_line_endings(root: Path, base: str, files: Sequence[str]) -> CheckResult:
    """Flag a file whose whitespace-only changed lines cover the whole file."""
    failures = []
    for rel in files:
        if not rel.endswith(REWRITE_SUFFIXES):
            continue
        total = _numstat_total(root, base, rel)
        real = _numstat_total(root, base, rel, "-w")
        lines = (root / rel).read_bytes().count(b"\n")
        whitespace = total - real
        if lines > 0 and whitespace >= lines:
            failures.append(
                f"{rel}: whole-file whitespace rewrite ({total} changed, "
                f"{real} semantic, {whitespace} whitespace-only, {lines} lines)"
            )
    return CheckResult("line-endings", "FAIL" if failures else "PASS", failures)


def _is_receipt_evidence(path: str) -> bool:
    """Custody snapshots are data; tests/receipts remains an executable suite."""
    parts = Path(path).parts
    return bool(parts) and (
        parts[0] == "receipts"
        or (len(parts) > 1 and parts[0].startswith("omega_engine_")
            and parts[1] == "receipts")
    )


def select_tests(
    root: Path, files: Sequence[str]
) -> tuple[list[str], set[str]]:
    """Return the selected test files and the subset the branch changed."""
    files = [p for p in files if not _is_receipt_evidence(p)]
    changed_tests = {p for p in files if is_test_file(p) and (root / p).is_file()}
    # A module's tests are looked for in its own top-level package only, so a
    # common stem such as ``state`` does not pull in every package's tests.
    wanted = {
        (Path(p).parts[0], f"test_{Path(p).stem}.py")
        for p in files
        if p.endswith(".py") and not is_test_file(p) and Path(p).stem != "__init__"
    }
    tracked = [
        p for p in _git(root, "ls-files", "*.py").splitlines()
        if not _is_receipt_evidence(p)
    ]
    matched = {p for p in tracked if (Path(p).parts[0], Path(p).name) in wanted}
    if provider_contract_change(files):
        matched.update(p for p in tracked if p.startswith("omega_engine_woland/tests/providers/") and is_test_file(p))
        matched.update(PROVIDER_CONSUMER_TESTS)
    selected = sorted(changed_tests) + sorted(matched - changed_tests)
    return selected, changed_tests


WDP_TESTS = (
    "omega_engine_applications/tests/test_wdp_reference_relocation.py",
    "omega_engine_applications/tests/test_wdp_product_frames.py",
    "omega_engine_applications/tests/wdp_kernel/test_kernel_kill_availability.py",
)
NATIVE_TEST_PREFIXES = (
    "omega_engine_woland/", "anomalon/omega_engine/pfp/",
    "anomalon/omega_engine/os/", "omega_engine_applications/",
    "omega_engine_prompt_civilization/",
)


def provider_owned_test(path: str) -> bool:
    return path.startswith("omega_engine_woland/tests/providers/") or path in PROVIDER_CONSUMER_TESTS


def wdp_owned_test(path: str) -> bool:
    return path in WDP_TESTS


WOLAND_CONNECT_FILES = (
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v004/runs/NEXT-W-1/connect.py",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v004/runs/NEXT-W-1/connect_manifest.json",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v001/runs/NEXT-W-1/traces.json",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v003/runs/NEXT-W-1/attachment_trace.json",
)
WOLAND_CONNECT_PREFIXES = (
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v001/",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v002/",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v003/",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v004/",
)


WOLAND_VERSION_ROOT = "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/"


def woland_crate(version: str) -> str:
    return f"{WOLAND_VERSION_ROOT}src/rust/omega_engine/woland_{version}/"


def woland_run(version: str) -> str:
    return f"{WOLAND_VERSION_ROOT}anomalon/omega_engine/woland_{version}/runs/NEXT-W-1/"


def woland_version_lanes(files: Sequence[str], version: str, inputs: Sequence[str],
                         *, unit_dependencies: Sequence[str] = ()) -> dict[str, bool]:
    crate = woland_crate(version)
    run = woland_run(version)
    exact_files = {
        run + "connect.py", run + "connect_manifest.json",
        woland_run("v005") + "replay.py",
    }
    if version == "v010":
        exact_files.add(woland_run("v001") + "traces.json")
    def source_input(path: str, name: str) -> bool:
        relative = path.removeprefix(woland_crate(name))
        return relative != path and (relative in ("Cargo.toml", "Cargo.lock")
                                     or (relative.startswith("src/") and relative.endswith(".rs")))
    return {
        f"woland_{version}": any(path.startswith(crate) or any(source_input(path, dep) for dep in unit_dependencies)
                                 for path in files),
        f"woland_{version}_connect": any(path in exact_files or any(source_input(path, name) for name in inputs)
                                         for path in files),
    }


def woland_connect_selected(files: Sequence[str]) -> bool:
    """True when the v004 replay's runner, manifest, fixtures, or crate inputs change."""
    return any(path in WOLAND_CONNECT_FILES or path.startswith(WOLAND_CONNECT_PREFIXES) for path in files)


def development_plan(root: Path, base: str) -> dict:
    """Select work before installing dependencies; never truncate test coverage."""
    files = affected_paths(root, base)
    selected, _ = select_tests(root, files)
    ci_change = any(p.startswith((".github/workflows/", ".github/requirements/"))
                    or p.endswith("/pr_fast_gate.py") for p in files)
    if ci_change:
        selected = sorted(set(selected) | {"anomalon/omega_engine/operations/tests/cicd/test_pr_fast_gate.py"})
    providers = (provider_contract_change(files)
                 or ".github/workflows/provider-contracts.yml" in files
                 or "omega_engine/crates_rs/Cargo.lock" in files
                 or any(provider_owned_test(p) for p in selected))
    wdp = (any(p.startswith(("omega_engine_applications/",
                            "anomalon/omega_engine/operations/research_workbench/")) for p in files
               # anomalon_web is not a WDP consumer; the web lane (P1) carries it.
               if not p.startswith(web_gate.WEB_ROOT + "/"))
           or ".github/workflows/wdp-paper-contract.yml" in files
           or any(wdp_owned_test(p) for p in selected))
    owned = [p for p in selected if (providers and provider_owned_test(p)) or (wdp and wdp_owned_test(p))]
    remaining = [p for p in selected if p not in owned]
    host = providers or any(p.startswith(NATIVE_TEST_PREFIXES) for p in remaining)
    example = any(p.startswith(("omega_engine/crates_rs/omega_wdp/",
                               "omega_engine/crates_rs/tests/omega_wdp/")) for p in files)
    integration = host or example or len(remaining) > DEFAULT_MAX_TEST_FILES
    return {
        "web": web_gate.web_impacted(root, files), "engine": engine_needed(files),
        "source_sha": _git(root, "rev-parse", "HEAD").strip(),
        "base_sha": _git(root, "rev-parse", base).strip(),
        "affected_paths": files, "selected_tests": selected, "delegated_tests": owned,
        "dev_tests": [] if integration else remaining,
        "integration_tests": remaining if integration else [],
        "providers": providers, "wdp": wdp, "integration": integration,
        "build_host": host, "build_example": example,
        "woland_v003": any(p.startswith("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v003/") for p in files),
        "woland_v004": any(p.startswith("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v004/") for p in files),
        "woland_v004_connect": woland_connect_selected(files),
        **woland_version_lanes(files, "v005", ("v004", "v005")),
        **woland_version_lanes(files, "v006", ("v005", "v006")),
        **woland_version_lanes(files, "v007", ("v006", "v007")),
        **woland_version_lanes(files, "v008", ("v007", "v008")),
        **woland_version_lanes(files, "v009", ("v008", "v009")),
        **woland_version_lanes(files, "v010", ("v001", "v009", "v010")),
        **woland_version_lanes(files, "v011", ("v001", "v010", "v011"), unit_dependencies=("v001",)),
        "notebooks": any(p.startswith("omega_engine_education/") for p in remaining),
        "paper_tools": False,
        "alpha_source": any("099_project_anomalon/000_the_alpha_engine_replayable_harness/code/" in p
                            for p in remaining),
    }


def engine_needed(files: Sequence[str]) -> bool:
    """False only when every change is a non-Python, non-Rust file inside the web app.

    Such a change cannot move the language census, the f64 contract or any
    selected pytest, so the Rust install and engine checks are skipped and
    the web job (P1) carries it. An empty diff still runs the engine lane.
    """
    if not files:
        return True
    return any(not p.startswith(web_gate.WEB_ROOT + "/") or p.endswith((".py", ".rs")) for p in files)


def check_web_dependencies(root: Path, files: Sequence[str], force: bool = False) -> CheckResult:
    if not force and not web_gate.web_impacted(root, files):
        return CheckResult("web-deps", "NOT_CHECKED", ["no web app, web dependency or web gate path changed"])
    problems = web_gate.manifest_problems(root)
    return CheckResult("web-deps", "FAIL" if problems else "PASS", problems)


def check_web(root: Path, files: Sequence[str], force: bool = False) -> CheckResult:
    if not force and not web_gate.web_impacted(root, files):
        return CheckResult("web", "NOT_CHECKED", ["no web app, web dependency or web gate path changed"])
    problems = web_gate.product_check_problems(root)
    return CheckResult("web", "FAIL" if problems else "PASS", problems)


def check_web_e2e(root: Path, release: bool) -> CheckResult:
    if not release:
        return CheckResult("web-e2e", "NOT_CHECKED", ["release lane only (--release-candidate)"])
    problems = web_gate.release_e2e_problems(root)
    return CheckResult("web-e2e", "FAIL" if problems else "PASS", problems)


def emit_plan(root: Path, base: str, output: str | None) -> int:
    plan = development_plan(root, base)
    rendered = json.dumps(plan, indent=2) + "\n"
    if output:
        Path(output).write_text(rendered, encoding="utf-8")
    print(rendered, end="")
    if target := os.environ.get("GITHUB_OUTPUT"):
        with Path(target).open("a", encoding="utf-8") as stream:
            for key, value in plan.items():
                if isinstance(value, bool):
                    stream.write(f"{key}={str(value).lower()}\n")
            stream.write(f"dev_tests={str(bool(plan['dev_tests'])).lower()}\n")
    if target := os.environ.get("GITHUB_STEP_SUMMARY"):
        with Path(target).open("a", encoding="utf-8") as stream:
            stream.write("## Development check selection\n\n```json\n" + rendered + "```\n")
    return 0


def _run_pytest(root: Path, rel: str) -> tuple[str, int, str]:
    basetemp = tempfile.mkdtemp(prefix="pr-fast-gate-")
    try:
        result = subprocess.run(
            [
                sys.executable, "-m", "pytest", "-q", "-x", "-p", "no:cacheprovider", "-o", "addopts=",
                "--import-mode=importlib", "--basetemp", basetemp, rel,
            ],
            cwd=root, capture_output=True, text=True, check=False,
            timeout=TEST_TIMEOUT_SECONDS,
        )
        tail = "\n".join((result.stdout + result.stderr).strip().splitlines()[-3:])
        return rel, result.returncode, tail
    except subprocess.TimeoutExpired:
        return rel, -1, f"timed out after {TEST_TIMEOUT_SECONDS}s"
    finally:
        shutil.rmtree(basetemp, ignore_errors=True)


def _failures_on_base(root: Path, base: str, tests: Sequence[str], workers: int) -> set[str]:
    """Return the tests among ``tests`` that also fail on the base commit."""
    base_dir = Path(tempfile.mkdtemp(prefix="pr-fast-gate-base-"))
    try:
        _git(root, "worktree", "add", "--detach", "--quiet", str(base_dir), base)
        present = [t for t in tests if (base_dir / t).is_file()]
        with ThreadPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(lambda t: _run_pytest(base_dir, t), present))
        return {rel for rel, code, _ in results if code != 0}
    finally:
        subprocess.run(
            ["git", "worktree", "remove", "--force", str(base_dir)],
            cwd=root, capture_output=True, check=False,
        )
        shutil.rmtree(base_dir, ignore_errors=True)


def configure_native_environment(root: Path) -> None:
    """Discover built native example binaries if the environment has not set them."""
    if "WDP_QUESTION_ENCODING_BINARY" not in os.environ:
        candidates = [
            root / "omega_engine" / "crates_rs" / "target" / "debug" / "examples" / "question_preserving_encoding",
            root / "omega_engine" / "crates_rs" / "target" / "debug" / "examples" / "question_preserving_encoding.exe",
            root / "target" / "debug" / "examples" / "question_preserving_encoding",
            root / "target" / "debug" / "examples" / "question_preserving_encoding.exe",
        ]
        target_dir = os.environ.get("CARGO_TARGET_DIR")
        if target_dir:
            candidates.insert(0, Path(target_dir) / "debug" / "examples" / "question_preserving_encoding")
            candidates.insert(1, Path(target_dir) / "debug" / "examples" / "question_preserving_encoding.exe")
        for candidate in candidates:
            if candidate.is_file():
                os.environ["WDP_QUESTION_ENCODING_BINARY"] = str(candidate.resolve())
                break
    if "OMEGA_SYMBOL_GAME_HOST" not in os.environ:
        host_candidates = [
            root / "omega_engine" / "crates_rs" / "target" / "debug" / "omega_symbol_game",
            root / "omega_engine" / "crates_rs" / "target" / "debug" / "omega_symbol_game.exe",
            root / "omega_engine" / "crates_rs" / "target" / "release" / "omega_symbol_game",
            root / "omega_engine" / "crates_rs" / "target" / "release" / "omega_symbol_game.exe",
            root / "target" / "debug" / "omega_symbol_game",
            root / "target" / "debug" / "omega_symbol_game.exe",
            root / "target" / "release" / "omega_symbol_game",
            root / "target" / "release" / "omega_symbol_game.exe",
        ]
        target_dir = os.environ.get("CARGO_TARGET_DIR")
        if target_dir:
            host_candidates.insert(0, Path(target_dir) / "debug" / "omega_symbol_game")
            host_candidates.insert(1, Path(target_dir) / "debug" / "omega_symbol_game.exe")
            host_candidates.insert(2, Path(target_dir) / "release" / "omega_symbol_game")
            host_candidates.insert(3, Path(target_dir) / "release" / "omega_symbol_game.exe")
        for candidate in host_candidates:
            if candidate.is_file():
                os.environ["OMEGA_SYMBOL_GAME_HOST"] = str(candidate.resolve())
                break


def check_tests(
    root: Path, base: str, files: Sequence[str], max_files: int, workers: int,
    lane: str = "all", release: bool = False,
) -> CheckResult:
    configure_native_environment(root)
    selected, changed_tests = select_tests(root, files)
    if lane != "all":
        plan = development_plan(root, base)
        selected = plan[f"{lane}_tests"]
    details = []
    provider_scope = provider_contract_change(files)
    if max_files > 0 and len(selected) > max_files and not provider_scope:
        return CheckResult("tests", "FAIL", [
            f"{len(selected)} tests exceed the bounded lane ({max_files}); run integration with --max-test-files=0",
        ])
    if not selected:
        return CheckResult("tests", "PASS", details + ["no test files selected"])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(lambda t: _run_pytest(root, t), selected))
    failed = {rel: tail for rel, code, tail in results if code != 0}
    untouched = sorted(rel for rel in failed if rel not in changed_tests) if not provider_scope else []
    red_on_base = _failures_on_base(root, base, untouched, workers) if untouched else set()
    blocking = False
    for rel, code, tail in results:
        if code == 0:
            details.append(f"PASS {rel}")
        elif rel in red_on_base and release:
            blocking = True
            details.append(f"RED_ON_BASE {rel} (fails on {base} too; blocking: release candidate)\n    "
                           + tail.replace("\n", "\n    "))
        elif rel in red_on_base:
            details.append(f"RED_ON_BASE {rel} (fails on {base} too; not blocking)")
        else:
            blocking = True
            details.append(f"FAIL {rel}\n    " + tail.replace("\n", "\n    "))
    return CheckResult("tests", "FAIL" if blocking else "PASS", details)


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="pr_fast_gate", description=__doc__.split("\n")[0])
    parser.add_argument("--base", default="origin/main", help="base revision (default origin/main)")
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--no-tests", action="store_true", help="skip the tests check")
    parser.add_argument("--max-test-files", type=int, default=DEFAULT_MAX_TEST_FILES)
    parser.add_argument("--workers", type=int, default=DEFAULT_WORKERS)
    parser.add_argument("--plan", action="store_true", help="emit the selected CI lanes without running checks")
    parser.add_argument("--plan-output", help="write the selection JSON for artifact retention")
    parser.add_argument("--tests-only", action="store_true", help="run the selected test lane only")
    parser.add_argument("--lane", choices=("all", "dev", "integration"), default="all")
    parser.add_argument("--no-web", action="store_true", help="leave the web checks (P1) to the CI web job")
    parser.add_argument("--web-only", action="store_true", help="run only line endings and the web checks (P1)")
    parser.add_argument("--release-candidate", action="store_true",
                        help="strict release mode: RED_ON_BASE blocks, web checks and E2E always run")
    parser.add_argument("--write-web-deps", action="store_true", help=f"regenerate {web_gate.MANIFEST}")
    return parser


def check_language_census(root: Path, base: str) -> CheckResult:
    """Live Python within the shrink-only budget (``omega_language_census``, Rust)."""
    crates = root / "omega_engine" / "crates_rs"
    tail = ["--repo-root", str(root), "check", "--base", base]
    command = ["cargo", "run", "--release", "--quiet", "--manifest-path",
               str(crates / "Cargo.toml"), "-p", "omega_language_census", "--", *tail]
    if shutil.which("cargo") is None:
        return CheckResult("language-census", "FAIL", ["cargo not found; the census is Rust"])
    try:
        result = subprocess.run(
            command, cwd=root, capture_output=True, text=True, check=False,
            timeout=TEST_TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired:
        return CheckResult("language-census", "FAIL", [f"timed out after {TEST_TIMEOUT_SECONDS}s"])
    lines = (result.stdout + result.stderr).strip().splitlines()
    return CheckResult("language-census", "PASS" if result.returncode == 0 else "FAIL", lines[-20:])


EVIDENCE_DIR = "omega_engine/crates_rs/omega_contracts/evidence"
EVIDENCE_SPEC = f"{EVIDENCE_DIR}/observation_cost_pilot.evidence_spec.json"
EVIDENCE_MANIFEST = f"{EVIDENCE_DIR}/observation_cost_pilot.evidence_manifest.json"
EVIDENCE_GATE_SOURCES = (EVIDENCE_DIR + "/", "omega_engine/crates_rs/omega_contracts/src/evidence_manifest.rs",
                         "omega_engine/crates_rs/omega_contracts/src/bin/evidence_gate.rs")


def check_evidence_gate(root: Path, files: Sequence[str]) -> CheckResult:
    """The pilot's recorded evidence matches the tree (Rust ``evidence_gate``, EC-16b)."""
    try:
        spec = json.loads((root / EVIDENCE_SPEC).read_text(encoding="utf-8"))
        pilot = {p for o in spec["obligations"] for p in o["contracts"] + o["rust_sources"]}
        pilot.update((spec["rust"]["workspace_manifest"], spec["rust"]["cargo_lock"], spec["lean_export_script"]))
        if spec.get("codex_pin"):
            pilot.add(spec["codex_pin"])
        prefixes = list(EVIDENCE_GATE_SOURCES)
        # Cargo metadata binds dependency manifests, while Lean binds its local
        # import closure. Select conservatively when those inputs can change.
        prefixes.append("omega_engine/crates_rs/omega_contracts/")
        for obligation in spec["obligations"]:
            if obligation.get("lean"):
                prefixes.append(obligation["lean"]["package_dir"].rstrip("/") + "/")
            if obligation.get("correspondence"):
                pilot.add(obligation["correspondence"]["record"])
                pilot.update(obligation["correspondence"]["inputs"])
    except (OSError, ValueError, KeyError, TypeError) as error:
        return CheckResult("evidence-gate", "FAIL", [f"{EVIDENCE_SPEC}: {error}"])
    if not any(f in pilot or f.startswith(tuple(prefixes)) or
               (f.startswith("omega_engine/crates_rs/") and f.endswith("/Cargo.toml")) for f in files):
        return CheckResult("evidence-gate", "NOT_CHECKED", ["no pilot evidence path changed"])
    if shutil.which("cargo") is None:
        return CheckResult("evidence-gate", "FAIL", ["cargo not found; the gate is Rust"])
    crates = root / "omega_engine" / "crates_rs"
    command = ["cargo", "run", "--release", "--quiet", "--manifest-path", str(crates / "Cargo.toml"),
               "-p", "omega_contracts", "--bin", "evidence_gate", "--",
               "check", "--root", str(root), "--spec", EVIDENCE_SPEC, "--manifest", EVIDENCE_MANIFEST]
    try:
        result = subprocess.run(command, cwd=root, capture_output=True, text=True, check=False,
                                timeout=TEST_TIMEOUT_SECONDS)
    except subprocess.TimeoutExpired:
        return CheckResult("evidence-gate", "FAIL", [f"timed out after {TEST_TIMEOUT_SECONDS}s"])
    # Keep named refusals after compiler diagnostics so truncation cannot hide them.
    lines = [x for x in (result.stderr + "\n" + result.stdout).strip().splitlines() if not x.startswith("OWED ")]
    return CheckResult("evidence-gate", "PASS" if result.returncode == 0 else "FAIL", lines[-20:])


def main(argv: Sequence[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    root = Path(_git(args.root, "rev-parse", "--show-toplevel").strip())
    if args.plan:
        return emit_plan(root, args.base, args.plan_output)
    if args.write_web_deps:
        return web_gate.write_manifest(root)
    if args.tests_only:
        result = check_tests(root, args.base, affected_paths(root, args.base),
                             args.max_test_files, args.workers, args.lane)
        print(json.dumps({"status": result.status, "details": result.details}, indent=2))
        return 1 if result.status == "FAIL" else 0
    os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")
    configure_native_environment(root)
    started = time.monotonic()
    files = changed_files(root, args.base)
    python_files = [p for p in files if p.endswith(".py")]
    print(f"pr_fast_gate: {len(files)} changed files ({len(python_files)} Python) vs {args.base}")
    touched = affected_paths(root, args.base)
    release = args.release_candidate
    if args.web_only:
        return _report([check_line_endings(root, args.base, files),
                        check_web_dependencies(root, touched, release), check_web(root, touched, release),
                        check_web_e2e(root, release)], started)
    results = [
        check_syntax(root, python_files),
        check_ruff(root, python_files),
        check_line_endings(root, args.base, files),
        check_rule_gate(root, touched),
        check_op_inventory(root, touched),
        check_skill_listing(root, touched),
        check_eager_loading(root, touched),
        check_f64_contract(root, args.base),
        check_provider_channel(root, args.base),
        check_py_float_contract(root, args.base),
        check_pfp_source(root, args.base),
        check_language_census(root, args.base),
        check_evidence_gate(root, touched),
        check_web_dependencies(root, touched, release),
    ]
    if args.no_web:
        results.append(CheckResult("web", "NOT_CHECKED", ["--no-web given; the CI web job runs it"]))
    else:
        results.append(check_web(root, touched, release))
    results.append(check_web_e2e(root, release))
    if args.no_tests:
        results.append(CheckResult("tests", "NOT_CHECKED", ["--no-tests given"]))
    else:
        results.append(check_tests(root, args.base, touched, args.max_test_files, args.workers, args.lane,
                                   release))
    return _report(results, started)


def _report(results: Sequence[CheckResult], started: float) -> int:
    for result in results:
        print(f"[{result.status}] {result.name}")
        for line in result.details:
            print(f"    {line}")
    elapsed = time.monotonic() - started
    failed = [r.name for r in results if r.status == "FAIL"]
    print(f"pr_fast_gate: {'FAIL ' + ', '.join(failed) if failed else 'PASS'} in {elapsed:.0f}s")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
