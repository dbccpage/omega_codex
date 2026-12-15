"""
--- yaml
title: audit_middleware
file_name: audit_middleware.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/
status: Crystallized
invariance_level: Tier 0
logic_system: Meta-9 Audit Logic
substrate: Python
---
"""

import ast
from pathlib import Path
from typing import NamedTuple


class AuditViolation(NamedTuple):
    rule_id: str
    sub_code: str
    line: int
    detail: str

class Meta9Auditor:
    """
    Sovereign Audit Middleware (Meta-9 / Meta-11).
    Enforces higher-order invariants on the kernel manifold.
    """

    def audit_file(self, file_path: Path) -> list[AuditViolation]:
        violations = []
        try:
            content = file_path.read_text(encoding="utf-8")
            tree = ast.parse(content)
        except Exception as e:
            violations.append(AuditViolation("META9", "PARSE_ERROR", 0, str(e)))
            return violations

        # Rule 023: Phonologic Resonance
        violations.extend(self._verify_rule_023(tree))

        # Rule 025: Linear-Budget Invariance (Engine Check)
        norm_path = file_path.as_posix()
        if "backend/engines" in norm_path:
            violations.extend(self._verify_rule_025(content, tree))

        # Rule 036: Export Boundary
        violations.extend(self._verify_rule_036(tree))

        # Rule 037: ADT Hygiene
        violations.extend(self._verify_rule_037(tree))

        # Rule 039: Meta-11 Silence Guard (Lambda Xi)
        violations.extend(self._verify_rule_039(tree))

        return violations

    def _verify_rule_023(self, tree: ast.AST) -> list[AuditViolation]:
        """Phonologic Resonance: Sum(ord(name)) % 7 == 0."""
        violations = []
        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                name = node.name
                # Exempt dunder methods (Substrate Invariants)
                if name.startswith("__") and name.endswith("__"):
                    continue

                val = sum(ord(c) for c in name)
                if val % 7 != 0:
                    violations.append(AuditViolation(
                        "023", "DISSONANCE", node.lineno,
                        f"Symbol '{name}' (sum {val}) is dssonant (val % 7 != 0)"
                    ))
        return violations

    def _verify_rule_025(self, content: str, tree: ast.AST) -> list[AuditViolation]:
        """Linear-Budget Invariance: Ensure engines use the scaffold."""
        violations = []
        has_scaffold_import = "anom_kernel_scaffold" in content or "morphism" in content
        if not has_scaffold_import:
             violations.append(AuditViolation(
                "025", "UNGROUNDED_ENGINE", 1,
                "Engine file lacks sovereign scaffold/morphism import (Rule 025)"
            ))
        return violations

    def _verify_rule_036(self, tree: ast.AST) -> list[AuditViolation]:
        """Export Boundary: All public modules must define __all__."""
        violations = []
        has_all = False
        for node in tree.body:
            if isinstance(node, ast.Assign):
                for target in node.targets:
                    if isinstance(target, ast.Name) and target.id == "__all__":
                        has_all = True
                        break
        if not has_all:
             violations.append(AuditViolation(
                "036", "MISSING_ALL", 1,
                "Module lacks explicit __all__ export boundary (Rule 036)"
            ))
        return violations

    def _verify_rule_037(self, tree: ast.AST) -> list[AuditViolation]:
        """ADT Hygiene: Sum-type constructors must be standalone (Ok(), not Result.Ok())."""
        violations = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Call):
                if isinstance(node.func, ast.Attribute):
                    if isinstance(node.func.value, ast.Name) and node.func.value.id == "Result":
                        if node.func.attr in ("Ok", "Err"):
                            violations.append(AuditViolation(
                                "037", "ADT_HYGIENE_VIOLATION", node.lineno,
                                f"Forbidden method dispatch on Result.{node.func.attr}. Use standalone constructor."
                            ))
        return violations

    def _verify_rule_039(self, tree: ast.AST) -> list[AuditViolation]:
        """Meta-11 Silence Guard: Ensure IAnomalon (Meta-10) contains no implementation."""
        violations = []
        for node in ast.walk(tree):
            if isinstance(node, ast.ClassDef) and node.name == "IAnomalon":
                for item in node.body:
                    if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        # Check body for anything other than '...' (Expr with Constant Ellipsis)
                        # or 'pass' or long strings (docstrings)
                        body = item.body
                        is_empty = False
                        if len(body) == 1:
                            stmt = body[0]
                            if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant) and stmt.value.value is Ellipsis:
                                is_empty = True
                            elif isinstance(stmt, ast.Pass):
                                is_empty = True
                        elif len(body) > 1:
                            # Might have a docstring followed by ellipsis
                            first = body[0]
                            if isinstance(first, ast.Expr) and isinstance(first.value, ast.Constant) and isinstance(first.value.value, str):
                                second = body[1]
                                if isinstance(second, ast.Expr) and isinstance(second.value, ast.Constant) and second.value.value is Ellipsis:
                                    is_empty = True

                        if not is_empty:
                             violations.append(AuditViolation(
                                "039", "POLLUTION_OF_THE_SILENCE", item.lineno,
                                f"Meta-11 Violation: IAnomalon method '{item.name}' contains concrete implementation. The Void must stay unmarked."
                            ))
        return violations

__all__ = ["AuditViolation", "Meta9Auditor"]
