"""
--- yaml
title: test_quality_gate
file_name: test_quality_gate.py
file_location: ~/anomalon/anomalon_kernel/gates/
status: Mature
invariance_level: Tier 1
logic_system: Profunctor / Topos
substrate: Python
---
"""

from __future__ import annotations

import ast
import logging
from dataclasses import dataclass
from pathlib import Path

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class WeakAssertionPattern:
    """A single weak assertion detected in a test file.

    Attributes:
        pattern_name: Short identifier for the pattern (e.g. ``"assert_true"``).
        description: Human-readable explanation of why this is weak.
        line_number: 1-based line number in the source file.
        source_line: The raw source line containing the assertion.
    """

    pattern_name: str
    description: str
    line_number: int
    source_line: str


@dataclass(frozen=True)
class TestQualityResult:
    """Aggregated result of test quality analysis across files.

    Attributes:
        passed: ``True`` if no violations were found.
        violations: All weak assertion patterns detected.
        test_count: Number of ``test_*`` functions found.
        files_scanned: Number of test files scanned.
    """

    passed: bool
    violations: list[WeakAssertionPattern]
    test_count: int
    files_scanned: int


class TestQualityGate:
    """AST-based analyser that detects weak assertion patterns in test files."""

    def check_file(self, file_path: Path) -> list[WeakAssertionPattern]:
        """Parse a Python file and detect weak assertion patterns.

        Patterns detected:
        1. ``assert True`` -- bare assert True
        2. ``assert False`` -- bare assert False
        3. ``assert <var> >= 0`` -- always-true for counts
        4. ``assert <var> >= 1`` -- suspiciously low bar
        5. ``assert <literal> == <literal>`` where both sides match (tautological)

        Args:
            file_path: Path to a Python source file.

        Returns:
            List of detected :class:`WeakAssertionPattern` instances.
        """
        source = file_path.read_text(encoding="utf-8")
        try:
            tree = ast.parse(source, filename=str(file_path))
        except SyntaxError:
            logger.warning("Syntax error parsing %s, skipping", file_path)
            return []

        source_lines = source.splitlines()
        violations: list[WeakAssertionPattern] = []

        for node in ast.walk(tree):
            if not isinstance(node, ast.Assert):
                continue

            test_node = node.test
            line_no = node.lineno
            source_line = source_lines[line_no - 1].strip() if line_no <= len(source_lines) else ""

            # Pattern 1 & 2: assert True / assert False
            if isinstance(test_node, ast.Constant) and isinstance(test_node.value, bool):
                value_str = str(test_node.value)
                violations.append(
                    WeakAssertionPattern(
                        pattern_name=f"assert_{value_str.lower()}",
                        description=f"Bare 'assert {value_str}' is a weak assertion",
                        line_number=line_no,
                        source_line=source_line,
                    )
                )
                continue

            # Patterns 3, 4, 5 require ast.Compare
            if not isinstance(test_node, ast.Compare):
                continue

            # Only handle single-operator comparisons
            if len(test_node.ops) != 1 or len(test_node.comparators) != 1:
                continue

            op = test_node.ops[0]
            left = test_node.left
            right = test_node.comparators[0]

            # Pattern 3 & 4: assert <var> >= 0 or assert <var> >= 1
            if isinstance(op, ast.GtE) and isinstance(right, ast.Constant):
                if right.value == 0:
                    violations.append(
                        WeakAssertionPattern(
                            pattern_name="assert_gte_zero",
                            description=("Assertion '>= 0' is almost always true for counts"),
                            line_number=line_no,
                            source_line=source_line,
                        )
                    )
                elif right.value == 1:
                    violations.append(
                        WeakAssertionPattern(
                            pattern_name="assert_gte_one",
                            description="Assertion '>= 1' sets a suspiciously low bar",
                            line_number=line_no,
                            source_line=source_line,
                        )
                    )

            # Pattern 5: assert <literal> == <literal> (tautological)
            if (
                isinstance(op, ast.Eq)
                and isinstance(left, ast.Constant)
                and isinstance(right, ast.Constant)
                and left.value == right.value
            ):
                violations.append(
                    WeakAssertionPattern(
                        pattern_name="tautological_assert",
                        description=(f"Tautological assertion: {left.value!r} == {right.value!r}"),
                        line_number=line_no,
                        source_line=source_line,
                    )
                )

        return violations

    def check_story_tests(self, test_paths: list[Path]) -> TestQualityResult:
        """Scan all provided test files and aggregate violations.

        Args:
            test_paths: Paths to Python test files.

        Returns:
            Aggregated :class:`TestQualityResult`.
        """
        all_violations: list[WeakAssertionPattern] = []
        files_scanned = 0

        for path in test_paths:
            if not path.is_file():
                logger.warning("Test path does not exist: %s", path)
                continue
            files_scanned += 1
            all_violations.extend(self.check_file(path))

        test_count = self.count_tests(test_paths)
        passed = len(all_violations) == 0

        return TestQualityResult(
            passed=passed,
            violations=all_violations,
            test_count=test_count,
            files_scanned=files_scanned,
        )

    def count_tests(self, test_paths: list[Path]) -> int:
        """Count test functions (``test_*``) using AST, without running pytest.

        Args:
            test_paths: Paths to Python test files.

        Returns:
            Total number of test functions found.
        """
        count = 0
        for path in test_paths:
            if not path.is_file():
                continue
            try:
                source = path.read_text(encoding="utf-8")
                tree = ast.parse(source, filename=str(path))
            except (OSError, SyntaxError):
                logger.warning("Cannot parse %s for test counting", path)
                continue

            for node in ast.walk(tree):
                if isinstance(node, ast.FunctionDef) and node.name.startswith("test_"):
                    count += 1
        return count


def enforce_quality_gate(test_paths: list[Path]) -> tuple[bool, str]:
    """Gate function compatible with :class:`GateRegistry`.

    Wraps :class:`TestQualityGate` to produce a ``(passed, reason)`` tuple.
    Returns ``(False, reason)`` if any weak assertion violations are found,
    ``(True, "OK")`` otherwise.

    Args:
        test_paths: Paths to Python test files to scan.

    Returns:
        Tuple of (passed, reason).
    """
    gate = TestQualityGate()
    result = gate.check_story_tests(test_paths)

    if not result.passed:
        violation_summary = "; ".join(
            f"{v.pattern_name} at line {v.line_number}: {v.source_line}" for v in result.violations
        )
        reason = (
            f"Test quality gate failed: {len(result.violations)} violation(s) "
            f"in {result.files_scanned} file(s). "
            f"Violations: {violation_summary}"
        )
        return (False, reason)

    return (True, "OK")
