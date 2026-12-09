#!/usr/bin/env python3
"""CI gate forbidding eager barrel ``__init__.py`` files and import-time heavy library loads.

AuthorityEffect: None.

Enforces three invariants across ``omega_engine_*`` bounded contexts:
1. ``EL1_EAGER_BARREL_INIT``: Any ``__init__.py`` that imports ``>= 3`` child submodules at
   module top level (outside ``if TYPE_CHECKING:``) must implement PEP 562 ``def __getattr__``,
   unless explicitly listed in ``EXPLICIT_NON_BARREL_INITS`` (which cannot grow).
2. ``EL2_HEAVY_IMPORT_IN_INIT``: No ``__init__.py`` may import ``numpy``, ``scipy``, ``sympy``,
   ``matplotlib``, ``networkx``, or ``pandas`` at module top level.
3. ``EL3_IMPORT_TIME_HEAVY_CASCADE``: Importing the primary ``omega_engine_*`` package roots in
   a clean interpreter must not load ``numpy``, ``scipy``, ``sympy``, ``matplotlib``,
   ``networkx``, or ``pandas`` into ``sys.modules``.
"""

from __future__ import annotations

import argparse
import ast
import subprocess
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

BOUNDED_CONTEXT_ROOTS: tuple[str, ...] = (
    "omega_engine_applications",
    "omega_engine_education",
    "omega_engine_epistemic_immune_system",
    "omega_engine_governance",
    "omega_engine_library",
    "anomalon/omega_engine/operads",
    "anomalon/omega_engine/os",
    "anomalon/omega_engine/operations",
    "anomalon/omega_engine/pfp",
    "omega_engine_prompt_civilization",
    "omega_engine_woland",
)

SKIP_PARTS: frozenset[str] = frozenset({
    "tests",
    "_archive",
    "archive",
    "evidence",
    "frozen_sources",
    "source_snapshot",
    "__pycache__",
    "documentation",
})

HEAVY_LIBRARIES: frozenset[str] = frozenset({
    "numpy",
    "scipy",
    "sympy",
    "matplotlib",
    "networkx",
    "pandas",
})

#: Closed set of non-barrel __init__.py modules that construct runtime rule tuples or
#: sys.modules identity aliases at import time. This set may only shrink.
EXPLICIT_NON_BARREL_INITS: frozenset[str] = frozenset()

PRIMARY_PROBE_PACKAGES: tuple[str, ...] = (
    "omega_engine_governance",
    "omega_engine_governance.domain.swarm_control",
    "omega_engine_governance.domain.shared_kernel.value_objects",
    "anomalon.omega_engine.pfp.domain.value_objects",
    "anomalon.omega_engine.pfp.domain.solvers",
    "anomalon.omega_engine.pfp.infrastructure.taxonomy",
    "omega_engine_woland.domain",
    "omega_engine_woland.use_cases.teamwork",
    "anomalon.omega_engine.operads.domain",
    "anomalon.omega_engine.operations.use_cases.cicd",
    "omega_engine_library.domain",
    "omega_engine_epistemic_immune_system.domain",
    "omega_engine_prompt_civilization.use_cases",
    "anomalon.omega_engine.os.domain",
)


@dataclass(frozen=True)
class EagerLoadingViolation:
    code: str
    path: str
    detail: str

    def format(self) -> str:
        return f"{self.code} {self.path}: {self.detail}"


def _iter_init_files(repo_root: Path) -> list[Path]:
    found: list[Path] = []
    for context in BOUNDED_CONTEXT_ROOTS:
        context_dir = repo_root / context
        if not context_dir.is_dir():
            continue
        for init_path in sorted(context_dir.rglob("__init__.py")):
            rel_parts = init_path.relative_to(repo_root).parts
            if any(part in SKIP_PARTS for part in rel_parts):
                continue
            found.append(init_path)
    return found


def check_init_ast(repo_root: Path, init_path: Path) -> list[EagerLoadingViolation]:
    rel = init_path.relative_to(repo_root).as_posix()
    try:
        source = init_path.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=rel)
    except (OSError, SyntaxError) as exc:
        return [EagerLoadingViolation("EL0_PARSE_ERROR", rel, str(exc))]

    violations: list[EagerLoadingViolation] = []
    pkg_prefix = ".".join(init_path.relative_to(repo_root).parent.parts)
    has_getattr = any(
        isinstance(node, ast.FunctionDef) and node.name == "__getattr__"
        for node in tree.body
    )
    child_submodules: set[str] = set()

    for node in tree.body:
        if isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".")[0] if node.level == 0 else ""
            if root_mod in HEAVY_LIBRARIES:
                violations.append(
                    EagerLoadingViolation(
                        "EL2_HEAVY_IMPORT_IN_INIT",
                        rel,
                        f"top-level import from heavy library {root_mod!r}",
                    )
                )
            if node.level == 1:
                if mod:
                    child_submodules.add(mod.split(".")[0])
                else:
                    for alias in node.names:
                        if alias.name != "*":
                            child_submodules.add(alias.name)
            elif node.level == 0 and mod.startswith(pkg_prefix + "."):
                remainder = mod[len(pkg_prefix) + 1 :]
                if remainder:
                    child_submodules.add(remainder.split(".")[0])
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in HEAVY_LIBRARIES:
                    violations.append(
                        EagerLoadingViolation(
                            "EL2_HEAVY_IMPORT_IN_INIT",
                            rel,
                            f"top-level import of heavy library {root_mod!r}",
                        )
                    )
                if alias.name.startswith(pkg_prefix + "."):
                    remainder = alias.name[len(pkg_prefix) + 1 :]
                    if remainder:
                        child_submodules.add(remainder.split(".")[0])

    if (
        len(child_submodules) >= 3
        and not has_getattr
        and rel not in EXPLICIT_NON_BARREL_INITS
    ):
        joined = ", ".join(sorted(child_submodules))
        violations.append(
            EagerLoadingViolation(
                "EL1_EAGER_BARREL_INIT",
                rel,
                f"imports {len(child_submodules)} child submodules ({joined}) at top level without PEP 562 __getattr__",
            )
        )
    return violations


def check_runtime_heavy_cascades(
    repo_root: Path,
    packages: Sequence[str] = PRIMARY_PROBE_PACKAGES,
) -> list[EagerLoadingViolation]:
    existing_packages = [
        pkg
        for pkg in packages
        if (repo_root / Path(*pkg.split("."))).exists()
        or (repo_root / (Path(*pkg.split(".")) .with_suffix(".py"))).exists()
    ]
    if not existing_packages:
        return []

    probe_code = (
        "import importlib, json, sys\n"
        f"heavy = {sorted(HEAVY_LIBRARIES)!r}\n"
        f"pkgs = {list(existing_packages)!r}\n"
        "bad = []\n"
        "for pkg in pkgs:\n"
        "    before = set(sys.modules)\n"
        "    importlib.import_module(pkg)\n"
        "    added = set(sys.modules) - before\n"
        "    loaded_heavy = sorted({m.split('.')[0] for m in added} & set(heavy))\n"
        "    if loaded_heavy:\n"
        "        bad.append((pkg, loaded_heavy))\n"
        "print(json.dumps(bad))\n"
    )
    result = subprocess.run(
        [sys.executable, "-c", probe_code],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    if result.returncode != 0:
        detail = (result.stderr or result.stdout).strip().splitlines()[-1:] or [
            f"probe exited {result.returncode}"
        ]
        return [
            EagerLoadingViolation(
                "EL3_IMPORT_TIME_HEAVY_CASCADE", "<runtime-probe>", detail[0]
            )
        ]
    import json

    bad: list[tuple[str, list[str]]] = json.loads(result.stdout.strip() or "[]")
    return [
        EagerLoadingViolation(
            "EL3_IMPORT_TIME_HEAVY_CASCADE",
            pkg,
            f"import-time load of heavy libraries: {', '.join(libs)}",
        )
        for pkg, libs in bad
    ]


def evaluate_eager_loading_gate(
    repo_root: Path,
    *,
    probe_runtime: bool = True,
) -> list[EagerLoadingViolation]:
    violations: list[EagerLoadingViolation] = []
    init_files = _iter_init_files(repo_root)
    if not init_files:
        return [
            EagerLoadingViolation(
                "EL0_NO_BOUNDED_CONTEXTS",
                str(repo_root),
                "no omega_engine_* __init__.py files found under repo_root",
            )
        ]
    for init_path in init_files:
        violations.extend(check_init_ast(repo_root, init_path))
    if probe_runtime and not violations:
        violations.extend(check_runtime_heavy_cascades(repo_root))
    return violations


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="eager_loading_gate",
        description="Check PEP 562 lazy barrel __init__.py discipline and zero import-time heavy library loads.",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path.cwd(),
        help="Repository root to audit (default: current working directory)",
    )
    parser.add_argument(
        "--no-runtime-probe",
        action="store_true",
        help="Run static AST checks only without subprocess import probe",
    )
    args = parser.parse_args(argv)
    root = args.repo_root.resolve()
    violations = evaluate_eager_loading_gate(
        root, probe_runtime=not args.no_runtime_probe
    )
    if violations:
        for v in violations:
            print(v.format())
        print(
            f"EAGER_LOADING_GATE_FAILED violations={len(violations)} AuthorityEffect=None"
        )
        return 1
    print("EAGER_LOADING_GATE_OK AuthorityEffect=None")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
