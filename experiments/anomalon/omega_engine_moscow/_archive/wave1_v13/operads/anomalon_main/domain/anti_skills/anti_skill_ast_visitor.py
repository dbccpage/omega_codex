from __future__ import annotations

import ast
from dataclasses import dataclass
from typing import Any, List, Sequence, Tuple
from .ast_checkers_support import scan_candidate_ast_for_anti_skills


class AntiSkillAstVisitor(ast.NodeVisitor):
    """AST visitor implementing the OEWAS anti-skill structural checks."""

    def __init__(self) -> None:
        from .ast_anti_skill_finding import AstAntiSkillFinding

        self.findings: List[AstAntiSkillFinding] = []

    def visit_ExceptHandler(self, node: ast.ExceptHandler) -> None:
        from .ast_anti_skill_finding import AstAntiSkillFinding

        if node.type is None:
            self.findings.append(
                AstAntiSkillFinding(
                    kind="ANTI-BARE-EXCEPT",
                    description="Bare except: clause detected (risks swallowing BaseException / KeyboardInterrupt)",
                    line_number=node.lineno,
                    column=node.col_offset,
                    node_type="ExceptHandler",
                    severity="BLOCKER",
                )
            )
        if len(node.body) == 1:
            first = node.body[0]
            if isinstance(first, ast.Pass) or (
                isinstance(first, ast.Return)
                and (
                    first.value is None
                    or (isinstance(first.value, ast.Constant) and first.value.value is None)
                )
            ):
                self.findings.append(
                    AstAntiSkillFinding(
                        kind="ANTI-SWALLOWED-EXCEPTION",
                        description="Exception handler swallows exception silently with pass or return None",
                        line_number=node.lineno,
                        column=node.col_offset,
                        node_type="ExceptHandler",
                        severity="BLOCKER",
                    )
                )
        self.generic_visit(node)

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self._check_mutable_defaults(node)
        self.generic_visit(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        self._check_mutable_defaults(node)
        self.generic_visit(node)

    def _check_mutable_defaults(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> None:
        from .ast_anti_skill_finding import AstAntiSkillFinding

        all_defaults = list(node.args.defaults) + [
            d for d in node.args.kw_defaults if d is not None
        ]
        for default in all_defaults:
            if isinstance(default, (ast.List, ast.Dict, ast.Set)):
                self.findings.append(
                    AstAntiSkillFinding(
                        kind="ANTI-MUTABLE-DEFAULT",
                        description=f"Mutable default argument in function '{node.name}' causes mutable shared state",
                        line_number=default.lineno,
                        column=default.col_offset,
                        node_type="FunctionDef",
                        severity="BLOCKER",
                    )
                )

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        from .ast_anti_skill_finding import AstAntiSkillFinding

        for alias in node.names:
            if alias.name == "*":
                mod_name = node.module or "..."
                self.findings.append(
                    AstAntiSkillFinding(
                        kind="ANTI-STAR-IMPORT",
                        description=f"Wildcard import 'from {mod_name} import *' pollutes namespace",
                        line_number=node.lineno,
                        column=node.col_offset,
                        node_type="ImportFrom",
                        severity="MAJOR",
                    )
                )
        self.generic_visit(node)

    def visit_Compare(self, node: ast.Compare) -> None:
        from .ast_anti_skill_finding import AstAntiSkillFinding

        for op, comparator in zip(node.ops, node.comparators):
            if isinstance(op, (ast.Is, ast.IsNot)):
                if isinstance(comparator, ast.Constant) and comparator.value not in (
                    None,
                    True,
                    False,
                    Ellipsis,
                ):
                    self.findings.append(
                        AstAntiSkillFinding(
                            kind="ANTI-LITERAL-IS-COMPARISON",
                            description=f"Literal identity comparison 'is {comparator.value!r}' (use ==)",
                            line_number=node.lineno,
                            column=node.col_offset,
                            node_type="Compare",
                            severity="BLOCKER",
                        )
                    )
                if isinstance(node.left, ast.Constant) and node.left.value not in (
                    None,
                    True,
                    False,
                    Ellipsis,
                ):
                    self.findings.append(
                        AstAntiSkillFinding(
                            kind="ANTI-LITERAL-IS-COMPARISON",
                            description=f"Literal identity comparison '{node.left.value!r} is ...' (use ==)",
                            line_number=node.lineno,
                            column=node.col_offset,
                            node_type="Compare",
                            severity="BLOCKER",
                        )
                    )
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> None:
        from .ast_anti_skill_finding import AstAntiSkillFinding

        func = node.func
        if isinstance(func, ast.Name):
            if func.id in ("eval", "exec"):
                self.findings.append(
                    AstAntiSkillFinding(
                        kind="ANTI-UNCONTRACTED-IO",
                        description=f"Dangerous dynamic code execution call to '{func.id}'",
                        line_number=node.lineno,
                        column=node.col_offset,
                        node_type="Call",
                        severity="BLOCKER",
                    )
                )
            elif func.id in ("load_dotenv", "find_dotenv"):
                self.findings.append(
                    AstAntiSkillFinding(
                        kind="ANTI-AMBIENT-CREDENTIAL-SEARCH",
                        description=f"Implicit ambient credential loader call '{func.id}'",
                        line_number=node.lineno,
                        column=node.col_offset,
                        node_type="Call",
                        severity="BLOCKER",
                    )
                )
        self.generic_visit(node)
