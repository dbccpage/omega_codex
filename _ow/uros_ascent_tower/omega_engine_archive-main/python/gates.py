"""
--- yaml
title: gates
file_name: gates.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/development/gates.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Sprint phase gates -- deterministic Python enforcement.

Sprint 118 STORY-118-002: Extracts the "HARD BLOCK" text checks from
SKILL.md files into pure Python functions using Path.exists().

Each check_*_gates() function returns a list of violation strings.
An empty list means the gate passed.
"""

from __future__ import annotations

from enum import Enum
from pathlib import Path


class SprintPhase(str, Enum):
    """Sprint workflow phases in execution order."""

    PLANNING = "planning"
    REVIEW = "review"
    EXECUTION = "execution"
    DEVOPS_REVIEW = "devops_review"
    RETROSPECTIVE = "retrospective"
    COMPLETE = "complete"


class GateViolation(Exception):
    """Raised when a sprint gate check fails.

    Attributes:
        phase: The phase whose gate was violated.
        gate_name: Short identifier for the specific gate.
        details: Human-readable explanation of the violation.
    """

    def __init__(self, phase: SprintPhase, gate_name: str, details: str) -> None:
        self.phase = phase
        self.gate_name = gate_name
        self.details = details
        super().__init__(f"[{phase.value}] {gate_name}: {details}")


def check_planning_gates(sprint_dir: Path) -> list[str]:
    """Check gates required to START the planning phase.

    Planning is the first phase and has no prerequisites --
    it always passes.

    Args:
        sprint_dir: Path to the sprint directory.

    Returns:
        Empty list (planning has no prerequisites).
    """
    # Planning is the entry point -- no prerequisites.
    return []


def check_review_gates(sprint_dir: Path) -> list[str]:
    """Check gates required to START the review phase.

    Extracted from sprint-review/SKILL.md Step 3 (Pre-Review Verification Gate).
    Requires: kickoff.md, quality_gates.md, sprint_*_plan.md

    Args:
        sprint_dir: Path to the sprint directory.

    Returns:
        List of violation descriptions (empty means gate passed).
    """
    violations: list[str] = []

    if not sprint_dir.exists():
        violations.append(f"Sprint directory does not exist: {sprint_dir}")
        return violations

    required_files = ["kickoff.md", "quality_gates.md"]
    for filename in required_files:
        if not (sprint_dir / filename).exists():
            violations.append(f"Missing required file: {filename}")

    # sprint_NNN_plan.md -- match any sprint plan file
    plan_files = list(sprint_dir.glob("sprint_*_plan.md"))
    if not plan_files:
        violations.append("Missing required file: sprint_*_plan.md")

    return violations


def check_execution_gates(sprint_dir: Path) -> list[str]:
    """Check gates required to START the execution phase.

    Execution requires an approved review.md file.

    Args:
        sprint_dir: Path to the sprint directory.

    Returns:
        List of violation descriptions (empty means gate passed).
    """
    violations: list[str] = []

    if not sprint_dir.exists():
        violations.append(f"Sprint directory does not exist: {sprint_dir}")
        return violations

    review_path = sprint_dir / "review.md"
    if not review_path.exists():
        violations.append("Missing required file: review.md")
        return violations

    # Check that review.md contains approval
    content = review_path.read_text(encoding="utf-8")
    if "APPROVED" not in content.upper():
        violations.append(
            "review.md exists but does not contain approval status. Sprint review must be APPROVED before execution."
        )

    return violations


def check_retrospective_gates(sprint_dir: Path) -> list[str]:
    """Check gates required to START the retrospective phase.

    Retrospective requires completion.md to exist.

    Args:
        sprint_dir: Path to the sprint directory.

    Returns:
        List of violation descriptions (empty means gate passed).
    """
    violations: list[str] = []

    if not sprint_dir.exists():
        violations.append(f"Sprint directory does not exist: {sprint_dir}")
        return violations

    if not (sprint_dir / "completion.md").exists():
        violations.append("Missing required file: completion.md")

    return violations


_GATE_DISPATCH: dict[SprintPhase, object] = {
    SprintPhase.PLANNING: check_planning_gates,
    SprintPhase.REVIEW: check_review_gates,
    SprintPhase.EXECUTION: check_execution_gates,
    SprintPhase.RETROSPECTIVE: check_retrospective_gates,
}


def enforce_gate(phase: SprintPhase, sprint_dir: Path) -> list[str]:
    """Dispatch to the correct gate checker for a given phase.

    Args:
        phase: The sprint phase to check gates for.
        sprint_dir: Path to the sprint directory.

    Returns:
        List of violation descriptions (empty means gate passed).

    Raises:
        GateViolation: If violations are found, raises with the first violation.
    """
    checker = _GATE_DISPATCH.get(phase)
    if checker is None:
        # Phases without explicit gates (DEVOPS_REVIEW, COMPLETE) pass.
        return []

    violations = checker(sprint_dir)  # type: ignore[operator]
    if violations:
        raise GateViolation(
            phase=phase,
            gate_name=f"{phase.value}_gate",
            details="; ".join(violations),
        )
    return []
