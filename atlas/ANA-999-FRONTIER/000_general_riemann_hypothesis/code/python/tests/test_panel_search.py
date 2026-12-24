"""Bounded adversarial scheduling tests; never execute an experiment main.

AuthorityEffect: None. Stub predicates isolate scheduling logic. They do not
validate any legacy numerical error formula or upgrade historical receipts.
"""
from __future__ import annotations

import ast
import copy
import math
import sys
from pathlib import Path
from types import SimpleNamespace

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.panel_search import (  # noqa: E402
    PanelSearchExhausted,
    PanelSearchInfeasible,
    first_feasible_panel,
)

EXPERIMENTS = ROOT / "experiments"


def _tree(cycle):
    paths = list(EXPERIMENTS.glob(f"exp_c{cycle:03d}_*.py"))
    assert len(paths) == 1
    return paths[0], ast.parse(paths[0].read_text(encoding="utf-8"))


def _extract_function(cycle, name, environment):
    path, tree = _tree(cycle)
    nodes = [node for node in ast.walk(tree) if isinstance(node, ast.FunctionDef) and node.name == name]
    assert len(nodes) == 1
    module = ast.Module(body=[nodes[0]], type_ignores=[])
    exec(compile(ast.fix_missing_locations(module), str(path), "exec"), environment)
    return environment[name]


def test_checked_integer_grid_matches_independent_exhaustive_threshold_census():
    # Exhaust the small declared domains independently, including odd end bounds.
    for step in (1, 2, 3):
        for lower in range(1, 10):
            for upper in range(lower, 14):
                grid = [n for n in range(lower, upper + 1) if n % step == 0]
                for threshold in range(0, 16):
                    if not grid:
                        with pytest.raises(ValueError, match="no admissible"):
                            first_feasible_panel(lambda n: n >= threshold, lower, upper, step=step)
                    else:
                        successes = [n for n in grid if n >= threshold]
                        if successes:
                            assert first_feasible_panel(
                                lambda n: n >= threshold, lower, upper, step=step
                            ) == successes[0]
                        else:
                            with pytest.raises(PanelSearchExhausted) as caught:
                                first_feasible_panel(lambda n: n >= threshold, lower, upper, step=step)
                            assert caught.value.last_checked == grid[-1]


@pytest.mark.parametrize("lower,upper,step", [
    (True, 4, 1), (1, 4.0, 1), (1, 4, False), (0, 4, 1),
    (4, 2, 1), (1, 4, 0), (1, 4, -1), (3, 3, 2),
])
def test_bad_or_empty_panel_domain_refuses(lower, upper, step):
    with pytest.raises(ValueError):
        first_feasible_panel(lambda n: True, lower, upper, step=step)


def test_infeasible_error_floor_names_exact_bound_and_does_not_search_further():
    checked = []
    def feasible(n):
        checked.append(n)
        return 0.25 + 1 / n**2 <= 0.25
    with pytest.raises(PanelSearchExhausted, match="C-probe: EXHAUSTED") as caught:
        first_feasible_panel(feasible, 2, 9, step=2, label="C-probe")
    exc = caught.value
    assert (exc.lower, exc.upper, exc.step, exc.last_checked) == (2, 9, 2, 8)
    assert checked == [8]


def test_feasible_even_upper_bound_is_not_misclassified_and_two_point_bracket_terminates():
    assert first_feasible_panel(lambda n: n >= 4, 2, 4, step=2) == 4
    assert first_feasible_panel(lambda n: n >= 2, 2, 4, step=2) == 2


def test_changed_predicate_cannot_return_an_unverified_result():
    calls = 0
    def unstable(n):
        nonlocal calls
        calls += 1
        return calls == 1
    with pytest.raises(PanelSearchExhausted):
        first_feasible_panel(unstable, 2, 2)


# This population is independently pinned, not derived from the helper's callers.
EXPECTED_LABELS = {
    "C010:nt_for_eps": 1,
    "C016:nt_for_ET": 1, "C016:nt_for_eps": 1,
    "C017:nx_for_Ea": 1, "C017:nx_weyl": 1,
    "C018:nt_for_ET": 1, "C018:nt_half": 1, "C018:nt_weyl": 1,
    "C019:nt_star": 1, "C019:nt_pos": 1,
    "C020:nt_star": 1, "C020:nt_pos": 1, "C020:nt_star_analytic": 1,
    "C021:nt_for": 1, "C022:nt_for": 1,
    "C023:nt_for": 1, "C023:nt_for:simp": 2, "C023:nt_for_c21": 1,
    "C025:nt_star": 2, "C031:nt_star": 2, "C032:nt_star": 2, "C033:nt_star": 2,
}


def _source_calls():
    calls = []
    for path in sorted(EXPERIMENTS.rglob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "first_feasible_panel":
                keywords = {keyword.arg: ast.literal_eval(keyword.value) for keyword in node.keywords}
                calls.append((path, node, keywords["label"], keywords["step"]))
    return calls


SOURCE_CALLS = _source_calls()


def test_every_confirmed_search_callsite_and_simpson_grid_is_present_exactly_once():
    assert len(SOURCE_CALLS) == 22
    assert {label: step for _, _, label, step in SOURCE_CALLS} == EXPECTED_LABELS
    assert len({path for path, _, _, _ in SOURCE_CALLS}) == 13


@pytest.mark.parametrize("path,call,label,step", SOURCE_CALLS, ids=[item[2] for item in SOURCE_CALLS])
@pytest.mark.parametrize("successful", [False, True], ids=["infeasible", "feasible"])
def test_each_actual_source_call_fails_closed_or_returns_a_feasible_minimum(path, call, label, step, successful):
    # Compile the actual source expression; only shrink its declared interval.
    # No experiment import, main body, receipt write, or costly numeric work.
    probe = copy.deepcopy(call)
    probe.args[1:3] = [ast.Constant(2), ast.Constant(8)]
    def error(n, *unused):
        return 0.0 if successful and n >= 4 else 1.0
    env = {
        "first_feasible_panel": first_feasible_panel, "target": 0.0,
        "target_eps": 0.0, "tau": 0.0, "E_need": 0.0, "E_need_weyl": 0.0,
        "c": 1.0, "c_star": 1.0, "mode": "simp", "lmin": 1.0,
        "M2_rig": 1.0, "M2_analytic": 1.0, "n_x_ultra": 1, "T0": 1,
        "eps": error, "eps_weyl": error, "et_nt": error, "E_arith": error,
        "E_W": error, "E_W_trap_c21": error,
        "budget_at_nt": lambda n: {"eps_weyl": error(n)},
        "E_T_at": lambda nx, nt, t: {"eps_weyl": error(nt)},
        "pred": lambda n: successful and n >= 4,
    }
    compiled = compile(ast.fix_missing_locations(ast.Expression(probe)), str(path), "eval")
    if successful:
        assert eval(compiled, env) == 4
    else:
        with pytest.raises(PanelSearchExhausted) as caught:
            eval(compiled, env)
        assert caught.value.label == label
        assert caught.value.last_checked == 8
        assert caught.value.step == step


def test_c021_nested_api_refuses_original_infeasible_upper_bound():
    function = _extract_function(21, "nt_for", {"first_feasible_panel": first_feasible_panel})
    with pytest.raises(PanelSearchExhausted, match="C021:nt_for"):
        function(lambda n: False, hi0=1001)
    assert function(lambda n: n >= 1001, hi0=1001) == 1001


def test_c022_nested_api_refuses_original_constant_error_counterexample():
    function = _extract_function(22, "nt_for", {
        "first_feasible_panel": first_feasible_panel, "eps": lambda *args: 1.0,
    })
    with pytest.raises(PanelSearchExhausted, match="C022:nt_for"):
        function(1.0, 0.0, hi0=1001)
    assert function(1.0, 1.0, hi0=1001) == 1000


@pytest.mark.parametrize("mode,upper", [("trap", 4), ("simp", 4), ("simp", 5)])
def test_c023_nested_api_never_returns_an_infeasible_ceiling(mode, upper):
    environment = {"first_feasible_panel": first_feasible_panel, "eps": lambda *args: 1.0}
    function = _extract_function(23, "nt_for", environment)
    with pytest.raises(PanelSearchExhausted, match="C023:nt_for"):
        function(1.0, mode, 0.0, hi0=upper)
    environment["eps"] = lambda n, *args: 0.0 if n >= 4 else 1.0
    assert function(1.0, mode, 0.0, hi0=upper) == 4


@pytest.mark.parametrize("need_name,label", [("need", "nt_for_EW"), ("needw", "nt_weyl")])
@pytest.mark.parametrize("need", [-1.0, 0.0])
def test_c017_actual_fixed_tail_branch_refuses_infeasible_schedules(need_name, label, need):
    path, tree = _tree(17)
    nodes = [
        node for node in ast.walk(tree)
        if isinstance(node, ast.If) and ast.unparse(node.test) == f"{need_name} <= 0"
    ]
    assert len(nodes) == 1
    env = {need_name: need, "PanelSearchInfeasible": PanelSearchInfeasible}
    with pytest.raises(PanelSearchInfeasible, match=f"C017:{label}: INFEASIBLE"):
        exec(compile(ast.Module(body=nodes, type_ignores=[]), str(path), "exec"), env)
    assert label not in env


@pytest.mark.parametrize("successful", [False, True])
def test_c016_actual_growth_loop_checks_before_exceeding_its_declared_bound(successful):
    path, tree = _tree(16)
    nodes = [
        node for node in ast.walk(tree)
        if isinstance(node, ast.While) and "next_nx" in ast.unparse(node)
    ]
    assert len(nodes) == 1
    checked = []
    def budget(nx, nt, t):
        checked.append(nx)
        return {"E01": 0.0 if successful and nx >= 5 else 1.0, "E_arith": 0.0}
    start = 2 if successful else 34_000_000
    env = {
        "nx_need": start, "n_x_ultra": start, "T0": 1, "target": 1.0,
        "E_T_at": budget, "PanelSearchExhausted": PanelSearchExhausted,
    }
    compiled = compile(ast.Module(body=nodes, type_ignores=[]), str(path), "exec")
    if successful:
        exec(compiled, env)
        assert env["nx_need"] == 7
        assert checked == [2, 4, 7]
    else:
        with pytest.raises(PanelSearchExhausted) as caught:
            exec(compiled, env)
        assert caught.value.last_checked == start
        assert caught.value.upper == 50_000_000
        assert checked == [start]
        assert env["nx_need"] <= 50_000_000


def _zero_side_stub(cycle):
    # The actual class method extracted from source with two cheap pure stubs.
    _, tree = _tree(cycle)
    gamma_name = "GAMMAS_40" if cycle == 6 else "GAMMAS_50"
    gammas = next(
        node.value for node in tree.body
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == gamma_name for t in node.targets)
    )
    env = {"Sequence": list, gamma_name: ast.literal_eval(gammas), "np": np}
    function = _extract_function(cycle, "zero_side", env)
    calls = []
    evaluations = []
    stub = SimpleNamespace(
        W_N=lambda b: evaluations.append("W_N") or {"T": 0.0},
        g_grid=lambda b: evaluations.append("g_grid") or [],
        hatg_cos=lambda b, t: calls.append(t) or 1.0,
        hatg_cos_exact=lambda b, t: calls.append(t) or 1.0,
    )
    return function, stub, calls, evaluations


@pytest.mark.parametrize("cycle", [6, 11])
@pytest.mark.parametrize("invalid", [100, -1, 51, 1.0, True, None])
def test_zero_sum_rejects_unavailable_or_noninteger_zero_count_before_evaluation(cycle, invalid):
    function, stub, calls, evaluations = _zero_side_stub(cycle)
    with pytest.raises(ValueError, match="K must be an integer"):
        function(stub, [], K=invalid)
    assert calls == []
    assert evaluations == []


@pytest.mark.parametrize("cycle,maximum", [(6, 40), (11, 50)])
@pytest.mark.parametrize("case", ["zero", "one", "penultimate", "maximum"])
def test_zero_count_matches_actual_sum_population_and_preserves_default(cycle, maximum, case):
    count = {"zero": 0, "one": 1, "penultimate": maximum - 1, "maximum": maximum}[case]
    function, stub, calls, _ = _zero_side_stub(cycle)
    result = function(stub, [], K=count)
    assert result["K"] == count
    assert result["zero_sum_K"] == 2 * count
    assert len(calls) == count + (600 if cycle == 6 else 800)
    if count == maximum:
        assert function(stub, []) == result
