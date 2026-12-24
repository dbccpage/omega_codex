import pytest
import math
from omega_epk.core import (
    State,
    PathSegment,
    ComposedPath,
)
from omega_kernels.evaluated_path import path_weight


def test_negative_cost_rejected():
    s_a = State(id="S_a")
    s_b = State(id="S_b")

    with pytest.raises(ValueError, match="cost must be non-negative"):
        PathSegment(id="seg1", source=s_a, target=s_b, cost=-1.0, eval_pass=True)

    s_c = State(id="S_c")
    seg1 = PathSegment(id="seg1", source=s_a, target=s_b, cost=1.0, eval_pass=True)
    seg2 = PathSegment(id="seg2", source=s_b, target=s_c, cost=1.0, eval_pass=True)
    with pytest.raises(ValueError, match="composed_cost must be non-negative"):
        ComposedPath(
            id="cp1", first=seg1, second=seg2, global_eval_pass=True, composed_cost=-0.5
        )


def test_empty_ids_rejected():
    with pytest.raises(ValueError, match="State id cannot be empty"):
        State(id="")

    with pytest.raises(ValueError, match="State id must be a string"):
        State(id=123)  # type: ignore[arg-type]

    s_a = State(id="S_a")
    s_b = State(id="S_b")

    with pytest.raises(ValueError, match="PathSegment id cannot be empty"):
        PathSegment(id="", source=s_a, target=s_b, cost=1.0, eval_pass=True)


def test_unglued_composed_paths_rejected():
    s_a = State(id="S_a")
    s_b = State(id="S_b")
    s_c = State(id="S_c")
    s_d = State(id="S_d")

    seg1 = PathSegment(id="seg1", source=s_a, target=s_b, cost=1.0, eval_pass=True)
    seg2 = PathSegment(id="seg2", source=s_c, target=s_d, cost=1.0, eval_pass=True)

    with pytest.raises(ValueError, match="not glued at boundary"):
        ComposedPath(id="cp1", first=seg1, second=seg2, global_eval_pass=True)


def test_invalid_beta_rejected():
    with pytest.raises(ValueError, match="beta must be non-negative"):
        path_weight(eval_pass=True, cost=1.0, beta=-0.1)


def test_nonfinite_and_bool_costs_rejected_at_core_boundary():
    s_a = State(id="S_a")
    s_b = State(id="S_b")

    with pytest.raises(ValueError, match="cost must be finite"):
        PathSegment(id="seg_nan", source=s_a, target=s_b, cost=math.nan, eval_pass=True)

    with pytest.raises(ValueError, match="cost must be finite"):
        PathSegment(id="seg_inf", source=s_a, target=s_b, cost=math.inf, eval_pass=True)

    with pytest.raises(ValueError, match="cost must be numeric, not bool"):
        PathSegment(id="seg_bool", source=s_a, target=s_b, cost=True, eval_pass=True)  # type: ignore[arg-type]


def test_eval_fields_must_be_bool():
    s_a = State(id="S_a")
    s_b = State(id="S_b")
    s_c = State(id="S_c")

    with pytest.raises(ValueError, match="eval_pass must be bool"):
        PathSegment(id="seg", source=s_a, target=s_b, cost=1.0, eval_pass=1)  # type: ignore[arg-type]

    seg1 = PathSegment(id="seg1", source=s_a, target=s_b, cost=1.0, eval_pass=True)
    seg2 = PathSegment(id="seg2", source=s_b, target=s_c, cost=1.0, eval_pass=True)
    with pytest.raises(ValueError, match="global_eval_pass must be bool"):
        ComposedPath(id="cp", first=seg1, second=seg2, global_eval_pass=1)  # type: ignore[arg-type]


def test_segment_requires_state_typed_endpoints():
    s_a = State(id="S_a")
    s_b = State(id="S_b")

    with pytest.raises(ValueError, match="source must be a State"):
        PathSegment(
            id="seg",
            source="S_a",  # type: ignore[arg-type]
            target=s_b,
            cost=1.0,
            eval_pass=True,
        )

    with pytest.raises(ValueError, match="target must be a State"):
        PathSegment(
            id="seg",
            source=s_a,
            target="S_b",  # type: ignore[arg-type]
            cost=1.0,
            eval_pass=True,
        )


def test_composed_path_requires_pathsegment_typed_parts():
    s_a = State(id="S_a")
    s_b = State(id="S_b")
    s_c = State(id="S_c")
    seg1 = PathSegment(id="seg1", source=s_a, target=s_b, cost=1.0, eval_pass=True)
    seg2 = PathSegment(id="seg2", source=s_b, target=s_c, cost=1.0, eval_pass=True)

    with pytest.raises(ValueError, match="first must be a PathSegment"):
        ComposedPath(
            id="cp",
            first="not-seg",  # type: ignore[arg-type]
            second=seg2,
            global_eval_pass=True,
        )

    with pytest.raises(ValueError, match="second must be a PathSegment"):
        ComposedPath(
            id="cp",
            first=seg1,
            second="not-seg",  # type: ignore[arg-type]
            global_eval_pass=True,
        )


def test_metadata_is_frozen_copy():
    metadata = {"outer": {"items": [1, 2]}}
    state = State(id="S_a", metadata=metadata)
    metadata["outer"]["items"].append(3)

    assert state.metadata["outer"]["items"] == (1, 2)
    with pytest.raises(TypeError):
        state.metadata["new"] = "blocked"  # type: ignore[index]
