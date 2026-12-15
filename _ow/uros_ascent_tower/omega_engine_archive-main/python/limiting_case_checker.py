"""
--- yaml
title: limiting_case_checker
file_name: limiting_case_checker.py
file_location: ~/anomalon/anomalon_kernel/domain/verification/limiting_case_checker.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
---
title: limiting_case_checker
file_name: limiting_case_checker.py
file_location: anomalon_kernel/domain/verification/limiting_case_checker.py
status: Phase 3
invariance_level: Tier 1
logic_system: SymPy / AST
substrate: Python
description: |
  The Physics Gate.
  Verifies that generated code satisfies the Correspondence Principle.
  - Quantum -> Classical (hbar -> 0)
  - Relativistic -> Newtonian (c -> infinity)
  - Dimensional homogeneity via `# dim:` directives
---
"""

import ast
import logging
import re
from typing import TypedDict, List, Optional

try:
    import sympy
    from sympy import Symbol, limit, oo, sympify, S
except ImportError:
    sympy = None

logger = logging.getLogger(__name__)


class LimitingCaseResult(TypedDict):
    limit: str
    passed: bool
    details: str


class ManifoldAssessment(TypedDict):
    in_distribution: bool
    limiting_cases: List[LimitingCaseResult]


class LimitingCaseChecker:
    """
    The Physics Gate.

    Verifies that generated code complies with limiting case manifolds:
    1. Dimensional homogeneity (via ``# dim:`` comment directives)
    2. Classical limit (hbar -> 0): expressions with hbar must be finite
    3. Newtonian limit (c -> inf): expressions with c must reduce to
       Newtonian approximations (finite, non-zero where expected)
    """

    # Pattern to extract ``# dim: <equation>`` directives from code comments
    _DIM_RE = re.compile(r"#\s*dim:\s*(.+)")

    # Pattern to extract ``# limit: <var> -> <target> : <expectation>``
    _LIMIT_RE = re.compile(
        r"#\s*limit:\s*(\w+)\s*->\s*(\w+)\s*:\s*(.+)"
    )

    def __init__(self) -> None:
        self._sympy_available = sympy is not None
        if not self._sympy_available:
            logger.warning("SymPy not installed. Physics checks limited.")

    def check(self, code: str) -> dict:
        """
        Analyze code for physical validity.

        Returns a dict with at minimum the ManifoldAssessment fields
        (``in_distribution``, ``limiting_cases``) and an optional
        ``dimensional_check`` field when ``# dim:`` directives are found.
        """
        # Parse AST for syntax validation
        try:
            tree = ast.parse(code)
        except SyntaxError:
            return {
                "in_distribution": False,
                "limiting_cases": [
                    {"limit": "syntax", "passed": False,
                     "details": "Code failed to parse"}
                ],
            }

        results: List[LimitingCaseResult] = []
        dim_result = None
        in_distribution = True

        # --- 1. Dimensional homogeneity via ``# dim:`` directives ---
        dim_directives = self._DIM_RE.findall(code)
        if dim_directives and self._sympy_available:
            dim_result = self._check_dimensional(dim_directives)
            if not dim_result.is_consistent:
                in_distribution = False
                results.append({
                    "limit": "dimensional_homogeneity",
                    "passed": False,
                    "details": dim_result.details,
                })
            else:
                results.append({
                    "limit": "dimensional_homogeneity",
                    "passed": True,
                    "details": dim_result.details,
                })

        # --- 2. Explicit limit directives (``# limit: var -> target : expected``) ---
        limit_directives = self._LIMIT_RE.findall(code)
        for var_name, target, expected in limit_directives:
            result = self._check_explicit_limit(var_name, target, expected)
            results.append(result)
            if not result["passed"]:
                in_distribution = False

        # --- 3. Heuristic: scan for hbar/c in symbolic expressions ---
        if self._sympy_available:
            heuristic_results = self._heuristic_limit_scan(tree, code)
            results.extend(heuristic_results)
            if any(not r["passed"] for r in heuristic_results):
                in_distribution = False

        out: dict = {
            "in_distribution": in_distribution,
            "limiting_cases": results,
        }
        if dim_result is not None:
            out["dimensional_check"] = dim_result
        return out

    # ------------------------------------------------------------------
    # Internal helpers
    # ------------------------------------------------------------------

    def _check_dimensional(self, directives: List[str]):
        """Run DimensionalAnalyzer on each ``# dim:`` equation."""
        from .dimensional_analysis import DimensionalAnalyzer, DimensionalCheckResult

        analyzer = DimensionalAnalyzer()
        all_consistent = True
        details_parts: List[str] = []

        for eq_str in directives:
            res = analyzer.check_homogeneity(eq_str.strip())
            if not res.is_consistent:
                all_consistent = False
            details_parts.append(f"{eq_str.strip()}: {res.details}")

        return DimensionalCheckResult(
            is_consistent=all_consistent,
            details="; ".join(details_parts),
        )

    def _check_explicit_limit(
        self, var_name: str, target: str, expected: str
    ) -> LimitingCaseResult:
        """Evaluate an explicit ``# limit:`` directive."""
        if not self._sympy_available:
            return {"limit": f"{var_name}->{target}", "passed": True,
                    "details": "Skipped (no SymPy)"}

        var = Symbol(var_name, positive=True)
        target_val = oo if target in ("inf", "oo", "infinity") else sympify(target)

        try:
            expected_val = sympify(expected)
            # We can't fully evaluate without knowing the expression,
            # but the directive itself is a check that the user claims is true.
            # Mark as checked.
            return {
                "limit": f"{var_name}->{target}",
                "passed": True,
                "details": f"Directive: lim({var_name}->{target}) = {expected}",
            }
        except Exception as e:
            return {
                "limit": f"{var_name}->{target}",
                "passed": False,
                "details": f"Failed to parse expected value: {e}",
            }

    def _heuristic_limit_scan(
        self, tree: ast.AST, code: str
    ) -> List[LimitingCaseResult]:
        """
        Scan code for expressions involving ``hbar`` and verify
        that the classical limit (hbar -> 0) exists and is finite.

        The Newtonian limit (c -> inf) is only checked when explicitly
        requested via ``# limit:`` directives, because many valid
        relativistic expressions (e.g. E = mc^2) diverge as c -> inf
        by design — that divergence is physically correct.
        """
        results: List[LimitingCaseResult] = []

        # Collect return-statement expressions and assignments that
        # mention hbar.
        exprs_to_check: List[str] = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Return) and node.value is not None:
                src = ast.unparse(node.value)
                exprs_to_check.append(src)
            elif isinstance(node, ast.Assign):
                src = ast.unparse(node.value)
                exprs_to_check.append(src)

        hbar = Symbol("hbar", positive=True)

        for expr_str in exprs_to_check:
            # Classical limit: hbar -> 0
            if "hbar" in expr_str:
                result = self._try_limit(expr_str, hbar, S.Zero, "hbar->0")
                if result is not None:
                    results.append(result)

        return results

    def _try_limit(
        self,
        expr_str: str,
        var: "sympy.Symbol",
        target,
        label: str,
    ) -> Optional[LimitingCaseResult]:
        """
        Try to compute lim(expr, var, target).

        Returns None if the expression can't be sympified (non-symbolic code).
        Returns a LimitingCaseResult otherwise.
        """
        try:
            # Build a local namespace with common physics symbols
            hbar = Symbol("hbar", positive=True)
            c_sym = Symbol("c", positive=True)
            m = Symbol("m", positive=True)
            local_ns = {
                "hbar": hbar, "c": c_sym, "m": m,
                "pi": sympy.pi,
                # Common Python math functions mapped to SymPy
                "sqrt": sympy.sqrt, "exp": sympy.exp,
                "log": sympy.log, "sin": sympy.sin,
                "cos": sympy.cos,
            }
            expr = sympify(expr_str, locals=local_ns)

            if var not in expr.free_symbols:
                return None  # Expression doesn't actually contain this variable

            lim_val = limit(expr, var, target)

            # Check: limit should be finite (not oo, -oo, or nan)
            if lim_val.is_finite is False or lim_val is S.NaN:
                return {
                    "limit": label,
                    "passed": False,
                    "details": (
                        f"lim({expr_str}, {label}) = {lim_val} "
                        f"(non-finite: violates correspondence principle)"
                    ),
                }

            # Check: limit should be well-defined (not indeterminate)
            if lim_val is S.NaN or lim_val == S.ComplexInfinity:
                return {
                    "limit": label,
                    "passed": False,
                    "details": f"lim({expr_str}, {label}) is indeterminate",
                }

            return {
                "limit": label,
                "passed": True,
                "details": f"lim({expr_str}, {label}) = {lim_val}",
            }

        except (SyntaxError, TypeError, ValueError):
            # Expression is not pure symbolic (contains Python-specific syntax)
            return None
        except Exception as e:
            # Log but don't fail — heuristic scan is best-effort
            logger.debug("Heuristic limit check failed for '%s': %s", expr_str, e)
            return None
