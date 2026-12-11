"""SAT certificate validation must not depend on any reference solver module."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from omega_engine_pfp.tests.demo_004.e_formal_math.c042_sat_with_drat_certificates.judge_packet.checkers import (
    problem_constraints,
)
from omega_engine_pfp.tests.demo_004.e_formal_math.c042_sat_with_drat_certificates.judge_packet.checkers.sat_checker import (
    check_sat_submission,
)
from omega_engine_pfp.tests.demo_004.e_formal_math.c042_sat_with_drat_certificates.reference_solver import (
    family_solvers,
)

CASES = (
    (
        {"family": "coloring", "n": 2, "k": 2, "edges": [[0, 1]]},
        {"colour": [0, 1]},
        {"colour": [0, 0]},
    ),
    (
        {"family": "php", "pigeons": 2, "holes": 3, "blocked": [[0, 2]]},
        {"assignment": [0, 1]},
        {"assignment": [2, 1]},
    ),
    (
        {"family": "latin_square", "order": 2, "prefilled": [[0, 0, 0]]},
        {"grid": [[0, 1], [1, 0]]},
        {"grid": [[1, 0], [0, 1]]},
    ),
    (
        {"family": "tseitin", "vertices": 2, "edges": [[0, 1]], "charges": [1, 1]},
        {"edge_values": [1]},
        {"edge_values": [0]},
    ),
    (
        {"family": "tiling", "rows": 1, "cols": 2, "tiles": [[[0, 0]], [[0, 1]]], "blocked": []},
        {"selected_tiles": [0, 1]},
        {"selected_tiles": [0]},
    ),
)


@pytest.mark.parametrize("case,valid,invalid", CASES)
def test_constraint_checks_reject_invalid_witnesses(case, valid, invalid):
    assert check_sat_submission(case, {"solution": valid})[0] is True
    assert check_sat_submission(case, {"solution": invalid})[0] is False


@pytest.mark.parametrize("value", [True, False, 1.0, "1"])
@pytest.mark.parametrize("case,valid,invalid", CASES)
def test_all_families_keep_strict_integer_rejection(case, valid, invalid, value):
    del invalid
    candidate = json.loads(json.dumps(valid))
    key = next(iter(candidate))
    if key == "grid":
        candidate[key][0][0] = value
    else:
        candidate[key][0] = value
    ok, message, _ = check_sat_submission(case, {"solution": candidate})
    assert ok is False
    assert "strict int" in message


def test_old_predicate_api_reexports_judge_owned_functions():
    names = (
        "check_coloring_solution",
        "check_php_solution",
        "check_latin_square_solution",
        "check_tseitin_solution",
        "check_tiling_solution",
        "check_problem_solution",
    )
    for name in names:
        assert getattr(family_solvers, name) is getattr(problem_constraints, name)
        assert getattr(family_solvers, name).__module__ == problem_constraints.__name__


def test_sat_judge_works_in_fresh_process_with_reference_imports_forbidden():
    root = next(
        parent
        for parent in Path(__file__).resolve().parents
        if (parent / "omega_engine_pfp/domain").is_dir()
    )
    script = """
import builtins
import json
import sys

original_import = builtins.__import__
def isolated_import(name, *args, **kwargs):
    if 'reference_solver' in name.split('.'):
        raise ImportError('reference solver is unavailable to this judge')
    return original_import(name, *args, **kwargs)
builtins.__import__ = isolated_import
from omega_engine_pfp.tests.demo_004.e_formal_math.c042_sat_with_drat_certificates.judge_packet.checkers.sat_checker import check_sat_submission
for case, valid, invalid in json.loads(sys.argv[1]):
    assert check_sat_submission(case, {'solution': valid})[0] is True
    assert check_sat_submission(case, {'solution': invalid})[0] is False
assert not any('reference_solver' in name.split('.') for name in sys.modules)
print('five valid and five invalid witnesses checked without a reference solver')
"""
    result = subprocess.run(
        [sys.executable, "-B", "-c", script, json.dumps(CASES)],
        cwd=root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=20,
        check=False,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.strip() == (
        "five valid and five invalid witnesses checked without a reference solver"
    )


@pytest.mark.parametrize("solution", [None, [], True, 1, "witness"])
def test_sat_submission_still_requires_solution_dictionary(solution):
    assert check_sat_submission(CASES[0][0], {"solution": solution})[0] is False


def test_unknown_family_is_not_accepted():
    assert check_sat_submission({"family": "unknown"}, {"solution": {}})[0] is False
