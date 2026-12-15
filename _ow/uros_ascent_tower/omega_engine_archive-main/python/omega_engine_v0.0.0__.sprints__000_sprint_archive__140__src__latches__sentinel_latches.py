"""
Sentinel Latches — Tier 0 enforcement for Sentinel arrow output.

Constraints enforced (from sealed Bedrock):
    SENTINEL_NO_GLOBAL_MUTABLE  — no module-level mutable state (AST check).
    SENTINEL_FLOAT_GRID         — all float literals on a discretization grid.

The Sentinel checks *compressed code* (Python source as a string)
returned by the Sentinel arrow under the key ``'code'``.
"""
from __future__ import annotations

import ast
import math
from typing import Any, Dict

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.latch import Score

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

_UPPER_RE_CHARS = set("ABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789")


def _is_upper_snake(name: str) -> bool:
    """Check if *name* looks like an UPPER_CASE constant (e.g. PI, MAX_N)."""
    return bool(name) and all(c in _UPPER_RE_CHARS for c in name)


# ---------------------------------------------------------------------------
# Individual latches
# ---------------------------------------------------------------------------

def no_global_mutable(code: str) -> Score:
    """Pass iff there is no module-level mutable assignment.

    Allowed: UPPER_CASE constants (e.g. ``PI = 3.14``, ``MAX_N = 100``).
    Forbidden: lower/mixed-case module-level assignments (e.g. ``state = []``).

    Uses Python ``ast`` — deterministic, no heuristics.
    """
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return Score.zero()

    for node in ast.iter_child_nodes(tree):
        if isinstance(node, (ast.Assign, ast.AugAssign)):
            targets = (
                node.targets if isinstance(node, ast.Assign) else [node.target]
            )
            for target in targets:
                if isinstance(target, ast.Name):
                    if not _is_upper_snake(target.id):
                        return Score.zero()
        elif isinstance(node, ast.AnnAssign):
            # Annotated assignments (e.g. ``state: list = []``) are also
            # module-level mutable state when they carry a value.
            if node.value is not None and isinstance(node.target, ast.Name):
                if not _is_upper_snake(node.target.id):
                    return Score.zero()
    return Score.one()


def floats_on_grid(code: str, grid: float) -> Score:
    """Pass iff every float literal lies on *grid*.

    A float ``f`` is on grid ``g`` iff ``f / g`` is close to an integer
    (within a small epsilon to handle FP noise).
    """
    if grid <= 0:
        return Score.zero()

    try:
        tree = ast.parse(code)
    except SyntaxError:
        return Score.zero()

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            ratio = node.value / grid
            if not math.isclose(ratio, round(ratio), abs_tol=1e-9):
                return Score.zero()
    return Score.one()


# ---------------------------------------------------------------------------
# Suite runner
# ---------------------------------------------------------------------------

def run_sentinel_suite(
    result_value: Any, ledger: GenesisLedger
) -> Dict[str, str]:
    """Run Sentinel latches against the code in *result_value*.

    Expects ``result_value`` to be a dict with ``'code': <str>``.
    Falls back to ``'source'`` or ``'module_code'`` keys.
    """
    code = ""
    if isinstance(result_value, dict):
        code = (
            result_value.get("code")
            or result_value.get("source")
            or result_value.get("module_code")
            or ""
        )

    proofs: Dict[str, str] = {}

    # SENTINEL_NO_GLOBAL_MUTABLE
    try:
        flag = ledger.get("SENTINEL_NO_GLOBAL_MUTABLE").bytes.endswith(
            b"true"
        )
    except KeyError:
        flag = False
    if flag:
        s = no_global_mutable(code)
        proofs["SENTINEL_NO_GLOBAL_MUTABLE"] = "pass" if s.passed else "fail"

    # SENTINEL_FLOAT_GRID
    grid: float = 0.001
    try:
        raw = (
            ledger.get("SENTINEL_FLOAT_GRID")
            .bytes.decode("utf-8")
            .split("=")[-1]
        )
        grid = float(raw)
    except (KeyError, ValueError):
        grid = 0.001
    s2 = floats_on_grid(code, grid)
    proofs["SENTINEL_FLOAT_GRID"] = "pass" if s2.passed else "fail"

    return proofs
