"""Gate: every swarm in the repository is a Woland specialisation.

A class named ``*Swarm`` or ``*Orchestrator`` (plus the council and panel runners) in
production code must either subclass ``OmegaEngineWolandSwarm`` and declare its own
``SPECIALIZATION``, or hold one: declare ``SPECIALIZATION`` and take a ``woland``
argument annotated ``OmegaEngineWolandSwarm`` that its constructor passes to
``bind_woland``. The exemption list is empty.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import inspect
import re
import subprocess
from pathlib import Path

import pytest

from omega_engine_woland.use_cases.base_swarm import specializations as specialization_module
from omega_engine_woland.use_cases.base_swarm.specializations import (
    SPECIALIZED_SWARMS,
    WORKLOAD_PROFILES_V01,
)
from omega_engine_woland.use_cases.base_swarm.woland_swarm import OmegaEngineWolandSwarm

REPO_ROOT = next(
    parent for parent in Path(__file__).resolve().parents if (parent / ".git").exists()
)
SKIP_PARTS = {
    ".git", ".venv", ".worktrees", "target", "__pycache__", ".pytest_cache",
    "node_modules", "dist", "build", ".agents", ".claude", ".codex",
    "tests", "tests_e2e", "retired",
}
NAME = re.compile(r"(Swarm|Orchestrator)\Z")
EXTRA_NAMES = {"CouncilMeetingRunner", "PanelRunnerUseCase"}
BASE = "OmegaEngineWolandSwarm"
#: Classes allowed to break the rule. Must stay empty.
EXEMPT: frozenset[tuple[str, str]] = frozenset()


def _base_names(node: ast.ClassDef) -> list[str]:
    names = []
    for base in node.bases:
        if isinstance(base, ast.Name):
            names.append(base.id)
        elif isinstance(base, ast.Attribute):
            names.append(base.attr)
    return names


def _declares_specialization(node: ast.ClassDef) -> bool:
    for item in node.body:
        if isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name):
            if item.target.id == "SPECIALIZATION" and item.value is not None:
                return True
        if isinstance(item, ast.Assign) and any(
            isinstance(target, ast.Name) and target.id == "SPECIALIZATION" for target in item.targets
        ):
            return True
    return False


def _holds_woland(node: ast.ClassDef) -> bool:
    init = next(
        (item for item in node.body if isinstance(item, ast.FunctionDef) and item.name == "__init__"),
        None,
    )
    if init is None:
        return False
    params = [*init.args.args, *init.args.kwonlyargs]
    annotated = any(
        param.arg == "woland" and param.annotation is not None and BASE in ast.unparse(param.annotation)
        for param in params
    )
    binds = any(
        isinstance(call, ast.Call)
        and isinstance(call.func, ast.Name)
        and call.func.id == "bind_woland"
        and call.args
        and isinstance(call.args[0], ast.Name)
        and call.args[0].id == "woland"
        for call in ast.walk(init)
    )
    return annotated and binds


def _python_files(root: Path) -> list[Path]:
    """Tracked and untracked files as git lists them, so ignored scratch trees are skipped."""
    if (root / ".git").exists():
        listed = subprocess.run(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "--", "*.py"],
            cwd=root,
            capture_output=True,
            text=True,
            check=True,
        ).stdout.splitlines()
        return [root / line for line in listed if (root / line).is_file()]
    return list(root.rglob("*.py"))


def scan(root: Path) -> list[tuple[str, str, str]]:
    """Return ``(path, class, reason)`` for every swarm class that is not a Woland one."""
    classes: dict[str, list[tuple[str, ast.ClassDef]]] = {}
    for path in _python_files(root):
        relative = path.relative_to(root)
        if (
            SKIP_PARTS.intersection(relative.parts)
            or any(part.startswith(".pytest_tmp_") for part in relative.parts)
            or path.name.startswith("test_")
        ):
            continue
        try:
            tree = ast.parse(path.read_text(encoding="utf-8"))
        except (SyntaxError, UnicodeDecodeError):
            continue
        for node in ast.walk(tree):
            if isinstance(node, ast.ClassDef):
                classes.setdefault(node.name, []).append((relative.as_posix(), node))

    def specialises(name: str, seen: frozenset[str] = frozenset()) -> bool:
        if name == BASE:
            return True
        if name in seen:
            return False
        return any(
            specialises(base, seen | {name})
            for _, node in classes.get(name, [])
            for base in _base_names(node)
        )

    def holds(name: str, seen: frozenset[str] = frozenset()) -> bool:
        """A class binds Woland itself, or inherits the binding from a scanned parent."""
        if name in seen:
            return False
        return any(
            _holds_woland(node) or any(holds(base, seen | {name}) for base in _base_names(node))
            for _, node in classes.get(name, [])
        )

    violations = []
    for name, found in classes.items():
        if name == BASE or not (NAME.search(name) or name in EXTRA_NAMES):
            continue
        for path, node in found:
            if (path, name) in EXEMPT:
                continue
            subclass = any(specialises(base) for base in _base_names(node))
            if not _declares_specialization(node):
                violations.append((path, name, "declares no SPECIALIZATION"))
            elif not (
                subclass
                or _holds_woland(node)
                or any(holds(base) for base in _base_names(node))
            ):
                violations.append((path, name, "neither specialises nor binds a Woland swarm"))
    return sorted(violations)


def test_every_swarm_in_the_repository_is_a_woland_specialisation() -> None:
    assert EXEMPT == frozenset()
    assert scan(REPO_ROOT) == []


def test_only_councils_and_paper_review_have_swarm_subclasses() -> None:
    declared = {
        cls.__name__
        for _, cls in inspect.getmembers(specialization_module, inspect.isclass)
        if cls.__module__ == specialization_module.__name__
        and issubclass(cls, OmegaEngineWolandSwarm)
    }
    assert declared == {"OmegaEngineGoverningCouncilsSwarm", "OmegaEnginePaperReviewSwarm"}
    assert {cls.__name__ for cls in SPECIALIZED_SWARMS} == declared


@pytest.mark.parametrize("swarm", SPECIALIZED_SWARMS, ids=lambda cls: cls.__name__)
def test_every_required_skill_exists(swarm) -> None:
    for skill in swarm.SPECIALIZATION.required_skills:
        assert (REPO_ROOT / ".agents" / "skills" / skill.lstrip("/") / "SKILL.md").is_file()


@pytest.mark.parametrize("name", sorted(WORKLOAD_PROFILES_V01))
def test_every_workload_profile_skill_exists(name: str) -> None:
    for skill in WORKLOAD_PROFILES_V01[name].required_skills:
        assert (REPO_ROOT / ".agents" / "skills" / skill.lstrip("/") / "SKILL.md").is_file()


@pytest.mark.parametrize(
    ("source", "reason"),
    [
        ("class RogueSwarm:\n    pass\n", "declares no SPECIALIZATION"),
        (
            "class LooseOrchestrator:\n"
            "    SPECIALIZATION = None\n"
            "    def __init__(self, woland):\n"
            "        self.woland = woland\n",
            "neither specialises nor binds a Woland swarm",
        ),
        (
            "class TypedOnlySwarm:\n"
            "    SPECIALIZATION = None\n"
            "    def __init__(self, woland: OmegaEngineWolandSwarm):\n"
            "        self.woland = woland\n",
            "neither specialises nor binds a Woland swarm",
        ),
        ("class ForeignSwarm(dict):\n    SPECIALIZATION = None\n", "neither specialises nor binds a Woland swarm"),
    ],
)
def test_the_gate_flags_planted_violations(tmp_path: Path, source: str, reason: str) -> None:
    (tmp_path / "pkg").mkdir()
    (tmp_path / "pkg" / "planted.py").write_text(source, encoding="utf-8")
    ((_, _, found),) = scan(tmp_path)
    assert found == reason


def test_the_gate_accepts_a_subclass_of_a_bound_holder(tmp_path: Path) -> None:
    (tmp_path / "pkg").mkdir()
    (tmp_path / "pkg" / "inherits.py").write_text(
        "class HolderSwarm:\n"
        "    SPECIALIZATION = None\n"
        "    def __init__(self, *, woland: OmegaEngineWolandSwarm):\n"
        "        self.woland = bind_woland(woland, self.SPECIALIZATION)\n"
        "class AuditedHolderSwarm(HolderSwarm):\n"
        "    SPECIALIZATION = None\n",
        encoding="utf-8",
    )
    assert scan(tmp_path) == []


def test_the_gate_accepts_a_subclass_and_a_bound_holder(tmp_path: Path) -> None:
    (tmp_path / "pkg").mkdir()
    (tmp_path / "pkg" / "good.py").write_text(
        "class OmegaEngineWolandSwarm:\n"
        "    SPECIALIZATION = None\n"
        "class GoodSwarm(OmegaEngineWolandSwarm):\n"
        "    SPECIALIZATION = None\n"
        "class GoodOrchestrator:\n"
        "    SPECIALIZATION = None\n"
        "    def __init__(self, *, woland: OmegaEngineWolandSwarm):\n"
        "        self.woland = bind_woland(woland, self.SPECIALIZATION)\n",
        encoding="utf-8",
    )
    assert scan(tmp_path) == []
