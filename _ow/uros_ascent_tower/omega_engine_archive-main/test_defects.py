import pytest
from omega_epk.core import (
    State,
    PathSegment,
    ComposedPath,
)
from omega_epk.defects import evaluator_gluing_defect
from omega_epk.defects import action_gluing_defect


def test_evaluator_defect_combinations():
    s_a = State(id="S_a")
    s_b = State(id="S_b")
    s_c = State(id="S_c")

    combinations = [
        # (E1, E2, Eg, expected_delta)
        (False, False, False, 0),
        (False, False, True, 1),
        (False, True, False, 0),
        (False, True, True, 1),
        (True, False, False, 0),
        (True, False, True, 1),
        (True, True, False, -1),
        (True, True, True, 0),
    ]

    for idx, (e1, e2, eg, expected) in enumerate(combinations):
        seg1 = PathSegment(
            id=f"seg1_{idx}", source=s_a, target=s_b, cost=1.0, eval_pass=e1
        )
        seg2 = PathSegment(
            id=f"seg2_{idx}", source=s_b, target=s_c, cost=1.0, eval_pass=e2
        )
        cp = ComposedPath(id=f"cp_{idx}", first=seg1, second=seg2, global_eval_pass=eg)
        assert evaluator_gluing_defect(cp) == expected, (
            f"Failed at combination {e1}, {e2}, {eg}"
        )


def test_defect_functions_require_composed_path():
    with pytest.raises(ValueError, match="path must be a ComposedPath"):
        evaluator_gluing_defect("not-a-path")  # type: ignore[arg-type]

    with pytest.raises(ValueError, match="path must be a ComposedPath"):
        action_gluing_defect("not-a-path")  # type: ignore[arg-type]
