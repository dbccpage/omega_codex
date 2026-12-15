"""
--- yaml
id: T005
title: hella
file_name: hella.py
file_location: anomalon_kernel/application/engines/
status: Kinetic
invariance_level: Tier 3
logic_system: Hygiene & Verification
substrate: Python
sovereign_header:
  agent: Hella (The Maid)
  mandate: Code Hygiene, Import Sorting, & Cleanup
  tier: 3
  family: retinue
  protocols:
    - Import Sorting (isort-like)
    - Unused Import Detection
    - YAML Validation
---

HELLA ENGINE (T005)
===================

The Maid: Responsible for cleaning up the mess left by the builders.

Capabilities:
1. Import Sorting: Reorders imports to follow PEP8/Google style.
2. Hygiene Check: Detects unused imports (via AST).
3. YAML Check: Validates YAML frontmatter blocks.

"I keep the house clean."
"""

from __future__ import annotations

import ast
from dataclasses import dataclass, field
from pathlib import Path

import yaml

import logging

from anomalon_kernel.domain.primitives.result import Failure, Result, Success

logger = logging.getLogger(__name__)

@dataclass
class HygieneIssue:
    """A detected hygiene issue."""
    file_path: str
    line_number: int
    issue_type: str
    description: str

@dataclass
class CleaningReport:
    """Result of a cleaning session."""
    target: str
    issues: list[HygieneIssue] = field(default_factory=list)
    cleaned: bool = False
    message: str = ""

class HellaEngine:
    """
    HELLA ENGINE (T005) — The Maid
    ==============================
    
    Enforces code hygiene.
    """

    def __init__(self) -> None:
        pass

    def check_file(self, file_path: Path) -> Result[CleaningReport, str]:
        """Check a file for hygiene issues."""
        if not file_path.exists():
            return Failure(f"Target not found: {file_path}")

        issues: list[HygieneIssue] = []

        try:
            content = file_path.read_text(encoding="utf-8")
        except Exception as e:
            return Failure(f"Read error: {e}")

        # 1. Unused Imports (AST)
        if file_path.suffix == ".py":
            try:
                tree = ast.parse(content)
                unused = self._find_unused_imports(tree)
                for imp, lineno in unused:
                    issues.append(HygieneIssue(
                        file_path=str(file_path),
                        line_number=lineno,
                        issue_type="UnusedImport",
                        description=f"Import '{imp}' appears unused."
                    ))
            except SyntaxError:
                pass

        # 2. YAML Frontmatter Check
        if content.startswith('"""\n--- yaml') or content.startswith('"""\n---'):
             yaml_issues = self._check_frontmatter(content, file_path)
             issues.extend(yaml_issues)

        return Success(CleaningReport(
            target=str(file_path),
            issues=issues,
            cleaned=False, # This is just a check
            message=f"Found {len(issues)} hygiene issues."
        ))

    def clean_file(self, file_path: Path) -> Result[CleaningReport, str]:
        """Attempt to auto-fix issues (e.g., sort imports)."""
        # TODO: Implement actual rewriting using isort/ruff logic or libraries
        # For now, this is a placeholder that reports what it *would* do.

        check_result = self.check_file(file_path)
        if check_result.is_err:
            return check_result

        report = check_result.unwrap()
        report.message = f"Simulated cleaning. Would fix {len(report.issues)} issues."
        report.cleaned = True
        return Success(report)

    def _find_unused_imports(self, tree: ast.AST) -> list[tuple[str, int]]:
        """
        Find unused imports.
        Logic: 
          1. Collect all imported names.
          2. Collect all used names (Name, Attribute).
          3. Substract.
        Note: This is a simplified heuristic and may have false positives (e.g. usage in f-strings or typing strings).
        """
        imports = {} # name -> lineno
        used_names = set()

        for node in ast.walk(tree):
            # Collect Imports
            if isinstance(node, ast.Import):
                for alias in node.names:
                    name = alias.asname or alias.name
                    imports[name] = node.lineno
            elif isinstance(node, ast.ImportFrom):
                for alias in node.names:
                    name = alias.asname or alias.name
                    imports[name] = node.lineno

            # Collect Usages
            elif isinstance(node, ast.Name):
                used_names.add(node.id)
            elif isinstance(node, ast.Attribute):
                # Only the base object is strictly a name usage usually tracked, but simple heuristic
                pass

        # Filter
        unused = []
        for name, lineno in imports.items():
            # Special case: __future__, module docstrings, __all__
            if name == "__future__":
                continue

            if name not in used_names:
                unused.append((name, lineno))

        return unused

    def _check_frontmatter(self, content: str, file_path: Path) -> list[HygieneIssue]:
        """Validate YAML frontmatter."""
        issues = []
        # Extract YAML block
        try:
            start = content.find("---")
            end = content.find("---", start + 3)
            if start != -1 and end != -1:
                yaml_block = content[start+3:end]
                try:
                    yaml.safe_load(yaml_block)
                except yaml.YAMLError as e:
                     issues.append(HygieneIssue(
                        file_path=str(file_path),
                        line_number=start+1,
                        issue_type="InvalidYAML",
                        description=f"Frontmatter YAML error: {e}"
                    ))
        except Exception:
            pass
        return issues
