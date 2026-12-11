"""No Python file imports a module the Woland spine retired.

Absolute and relative imports are both resolved, in production and test code alike.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import subprocess
from pathlib import Path

REPO_ROOT = next(
    parent for parent in Path(__file__).resolve().parents if (parent / ".git").exists()
)
RETIRED_MODULES = frozenset(
    {
        "omega_engine_woland.base_swarm",
        "omega_engine_woland.scene_runtime",
        "omega_engine_woland.domain.seat_routing",
        "omega_engine_woland.infrastructure.intelligence_root",
        "omega_engine_woland.infrastructure.openrouter_seat_adapter",
        "omega_engine_woland.infrastructure.woland_retinue_adapter",
        "omega_engine_woland.use_cases.research_swarm.orchestrator",
        "omega_engine_operating_system.adapters.prompt_civ.multi_agent_bout_crash_harness",
        "omega_engine_prompt_civilization.infrastructure.probes.multi_agent_bout_crash_harness",
    }
)
#: Names removed from modules that still exist.
RETIRED_NAMES = frozenset(
    {
        ("omega_engine_operating_system.composition", "compose_woland_swarm_runtime"),
        ("omega_engine_woland.domain.research_swarm.ports", "ResearchSwarmPort"),
    }
)


def _module_of(path: Path, root: Path) -> list[str]:
    parts = list(path.relative_to(root).with_suffix("").parts)
    return parts[:-1] if parts[-1] == "__init__" else parts


def imported(path: Path, root: Path) -> set[tuple[str, str | None]]:
    """``(module, name)`` pairs a file imports; ``name`` is None for ``import module``."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    package = _module_of(path, root)
    if path.name != "__init__.py":
        package = package[:-1]
    found: set[tuple[str, str | None]] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            found.update((alias.name, None) for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            if node.level:
                base = package[: len(package) - (node.level - 1)] if node.level > 1 else package
                module = ".".join([*base, *(node.module.split(".") if node.module else [])])
            else:
                module = node.module or ""
            for alias in node.names:
                found.add((module, alias.name))
                found.add((f"{module}.{alias.name}", None))
    return found


def violations(root: Path, files: list[Path]) -> list[str]:
    hits = []
    for path in files:
        try:
            pairs = imported(path, root)
        except (SyntaxError, UnicodeDecodeError):
            continue
        for module, name in pairs:
            if module in RETIRED_MODULES or (module, name) in RETIRED_NAMES:
                hits.append(f"{path.relative_to(root).as_posix()}: {module} {name or ''}".strip())
    return sorted(set(hits))


def _listed_python_files(root: Path) -> list[Path]:
    listed = subprocess.run(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "--", "*.py"],
        cwd=root,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    return [root / line for line in listed if (root / line).is_file()]


def test_no_file_imports_a_retired_module() -> None:
    assert violations(REPO_ROOT, _listed_python_files(REPO_ROOT)) == []


def test_the_scan_resolves_relative_and_absolute_imports(tmp_path: Path) -> None:
    package = tmp_path / "omega_engine_woland" / "use_cases"
    package.mkdir(parents=True)
    planted = {
        "a.py": "from omega_engine_woland.base_swarm import OmegaEngineWolandSwarm\n",
        "b.py": "from ..scene_runtime import build_research_swarm\n",
        "c.py": "import omega_engine_woland.domain.seat_routing\n",
        "d.py": "from omega_engine_operating_system.composition import compose_woland_swarm_runtime\n",
        "e.py": "from .research_swarm import orchestrator\n",
        "clean.py": "from omega_engine_woland.runtime import build_woland_swarm\n",
    }
    for name, source in planted.items():
        (package / name).write_text(source, encoding="utf-8")
    found = violations(tmp_path, sorted(package.glob("*.py")))
    assert [hit.split(":")[0].rsplit("/", 1)[1] for hit in found] == ["a.py", "b.py", "c.py", "d.py", "e.py"]
