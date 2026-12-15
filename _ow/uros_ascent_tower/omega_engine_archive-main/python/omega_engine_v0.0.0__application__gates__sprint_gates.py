"""
--- yaml
title: sprint_gates
file_name: sprint_gates.py
file_location: ~/anomalon/anomalon_kernel/gates/
status: Mature
invariance_level: Tier 1
logic_system: Profunctor / Topos
substrate: Python
---
"""

from __future__ import annotations

import logging
import subprocess
from pathlib import Path
from typing import Any, Callable

logger = logging.getLogger(__name__)


def check_sprint_planning_review_approved(sprint_dir: Path) -> tuple[bool, str]:
    required_files: dict[str, str] = {
        "kickoff.md": "kickoff.md",
        "quality_gates.md": "quality_gates.md",
        "review.md": "review.md",
    }
    missing: list[str] = []
    for label, filename in required_files.items():
        if not (sprint_dir / filename).is_file():
            missing.append(label)
    plan_files = list(sprint_dir.glob("*_plan.md"))
    if not plan_files:
        missing.append("*_plan.md (sprint plan)")
    if missing:
        return (False, f"Missing required files: {', '.join(missing)}")
    review_path = sprint_dir / "review.md"
    try:
        review_content = review_path.read_text(encoding="utf-8")
    except OSError as exc:
        return (False, f"Cannot read review.md: {exc}")
    if "approved" not in review_content.lower():
        return (False, "review.md does not contain 'APPROVED'")
    return (True, "Sprint planning review approved")


def check_execution_complete(sprint_dir: Path) -> tuple[bool, str]:
    completion_path = sprint_dir / "completion.md"
    if not completion_path.is_file():
        return (False, "completion.md not found in sprint directory")
    try:
        content = completion_path.read_text(encoding="utf-8").strip()
    except OSError as exc:
        return (False, f"Cannot read completion.md: {exc}")
    if not content:
        return (False, "completion.md exists but is empty")
    if "## Summary" not in content and "summary" not in content.lower():
        return (False, "completion.md missing expected content markers")
    return (True, "Execution complete")


def check_environment_clean() -> tuple[bool, str]:
    result = subprocess.run(
        ["git", "status", "--porcelain"],
        capture_output=True,
        text=True,
        check=False,
    )
    if result.stdout.strip():
        return (False, f"Uncommitted changes: {result.stdout.strip()}")
    return (True, "Working tree clean")


def check_branch_match(sprint_id: str) -> tuple[bool, str]:
    result = subprocess.run(
        ["git", "branch", "--show-current"],
        capture_output=True,
        text=True,
        check=False,
    )
    actual = result.stdout.strip()
    expected = f"sprint-{sprint_id}"
    if actual != expected:
        return (False, f"Expected branch {expected}, got {actual}")
    return (True, f"On correct branch {expected}")


class GateRegistry:
    def __init__(self) -> None:
        self._gates: dict[str, Callable[..., tuple[bool, str]]] = {}

    def register(self, name: str, gate: Callable[..., tuple[bool, str]]) -> None:
        self._gates[name] = gate
        logger.debug("Registered gate '%s'", name)

    def check(self, name: str, **kwargs: Any) -> tuple[bool, str]:
        gate = self._gates.get(name)
        if gate is None:
            return (True, "No gate registered")
        return gate(**kwargs)

    @classmethod
    def create_default(cls) -> GateRegistry:
        registry = cls()
        registry.register("sprint_planning_review_approved", check_sprint_planning_review_approved)
        registry.register("execution_complete", check_execution_complete)
        registry.register("environment_clean", check_environment_clean)
        registry.register("branch_match", check_branch_match)
        return registry
