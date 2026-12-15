from omega_epk.schemas import (
    validate_and_normalize_row,
)
from omega_types.refusal import Refusal


def _refuse(row):
    result = validate_and_normalize_row(row)
    assert isinstance(result, Refusal)
    return result


def test_valid_row_parsing():
    row = {
        "task_id": "swe_123",
        "example_type": "swe",
        "source_state": "S_a",
        "boundary_state": "S_b",
        "target_state": "S_c",
        "first_local_pass": True,
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": 1.2,
        "second_cost": 0.7,
        "composed_cost": 2.0,
        "label": "cross_module_dependency",
        "metadata": {"repo": "my_repo"},
    }
    cp = validate_and_normalize_row(row)
    assert cp.id == "swe_123"
    assert cp.first.source.id == "S_a"
    assert cp.first.target.id == "S_b"
    assert cp.second.source.id == "S_b"
    assert cp.second.target.id == "S_c"
    assert cp.first.eval_pass is True
    assert cp.second.eval_pass is True
    assert cp.global_eval_pass is False
    assert cp.first.cost == 1.2
    assert cp.second.cost == 0.7
    assert cp.composed_cost == 2.0
    assert cp.metadata["label"] == "cross_module_dependency"
    assert cp.metadata["example_type"] == "swe"
    assert cp.metadata["repo"] == "my_repo"
    assert cp.first.metadata["label"] == "cross_module_dependency"
    assert cp.first.metadata["example_type"] == "swe"
    assert cp.second.metadata["example_type"] == "swe"


def test_missing_required_fields():
    row = {
        "task_id": "swe_123",
        "example_type": "swe",
        "source_state": "S_a",
        # missing boundary_state
        "target_state": "S_c",
        "first_local_pass": True,
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": 1.2,
        "second_cost": 0.7,
    }
    result = _refuse(row)
    assert "Missing required field" in result.reason


def test_invalid_booleans_rejected():
    row = {
        "task_id": "swe_123",
        "example_type": "swe",
        "source_state": "S_a",
        "boundary_state": "S_b",
        "target_state": "S_c",
        "first_local_pass": "yes",  # not a bool
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": 1.2,
        "second_cost": 0.7,
    }
    result = _refuse(row)
    assert "must be a boolean" in result.reason


def test_negative_costs_rejected():
    row = {
        "task_id": "swe_123",
        "example_type": "swe",
        "source_state": "S_a",
        "boundary_state": "S_b",
        "target_state": "S_c",
        "first_local_pass": True,
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": -1.2,  # negative
        "second_cost": 0.7,
    }
    result = _refuse(row)
    assert "must be non-negative" in result.reason


def test_invalid_cost_types_rejected():
    base_row = {
        "task_id": "swe_123",
        "example_type": "swe",
        "source_state": "S_a",
        "boundary_state": "S_b",
        "target_state": "S_c",
        "first_local_pass": True,
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": 1.2,
        "second_cost": 0.7,
    }

    # Nan cost
    row_nan = base_row.copy()
    row_nan["first_cost"] = float("nan")
    assert "must be finite" in _refuse(row_nan).reason

    # Inf cost
    row_inf = base_row.copy()
    row_inf["second_cost"] = float("inf")
    assert "must be finite" in _refuse(row_inf).reason

    # Boolean cost (coercion rejection)
    row_bool = base_row.copy()
    row_bool["first_cost"] = True
    assert "must be numeric, not boolean" in _refuse(row_bool).reason


def test_invalid_string_types_rejected():
    base_row = {
        "task_id": "swe_123",
        "example_type": "swe",
        "source_state": "S_a",
        "boundary_state": "S_b",
        "target_state": "S_c",
        "first_local_pass": True,
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": 1.2,
        "second_cost": 0.7,
    }

    # task_id as integer
    row_int = base_row.copy()
    row_int["task_id"] = 123
    assert "must be a string" in _refuse(row_int).reason

    # empty task_id
    row_empty = base_row.copy()
    row_empty["task_id"] = "   "
    assert "cannot be empty" in _refuse(row_empty).reason

    for key in ("source_state", "boundary_state", "target_state"):
        row_blank = base_row.copy()
        row_blank[key] = " "
        assert "cannot be empty" in _refuse(row_blank).reason


def test_unsafe_metadata_rejected():
    base_row = {
        "task_id": "swe_123",
        "example_type": "swe",
        "source_state": "S_a",
        "boundary_state": "S_b",
        "target_state": "S_c",
        "first_local_pass": True,
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": 1.2,
        "second_cost": 0.7,
    }

    # metadata not dict
    row_meta_str = base_row.copy()
    row_meta_str["metadata"] = "not_a_dict"
    assert "metadata must be an object/dict" in _refuse(row_meta_str).reason

    # metadata trying to override label
    row_override = base_row.copy()
    row_override["metadata"] = {"label": "injected_label"}
    assert (
        "metadata dictionary cannot contain the key 'label'"
        in _refuse(row_override).reason
    )


def test_unknown_example_type_rejected():
    row = {
        "task_id": "swe_123",
        "example_type": "invalid_type",  # invalid
        "source_state": "S_a",
        "boundary_state": "S_b",
        "target_state": "S_c",
        "first_local_pass": True,
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": 1.2,
        "second_cost": 0.7,
    }
    result = _refuse(row)
    assert "Unknown example type" in result.reason


def test_non_dict_row_rejected():
    result = _refuse(["not", "a", "dict"])  # type: ignore[arg-type]
    assert "JSON object/dict" in result.reason


def test_composed_cost_none_and_invalid_values():
    base_row = {
        "task_id": "swe_123",
        "example_type": "swe",
        "source_state": "S_a",
        "boundary_state": "S_b",
        "target_state": "S_c",
        "first_local_pass": True,
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": 1.2,
        "second_cost": 0.7,
        "composed_cost": None,
    }
    cp = validate_and_normalize_row(base_row)
    assert cp.composed_cost is None

    for bad in (float("nan"), float("inf"), -0.1):
        row_bad = base_row.copy()
        row_bad["composed_cost"] = bad
        _refuse(row_bad)


def test_label_non_string_rejected():
    row = {
        "task_id": "swe_123",
        "example_type": "swe",
        "source_state": "S_a",
        "boundary_state": "S_b",
        "target_state": "S_c",
        "first_local_pass": True,
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": 1.2,
        "second_cost": 0.7,
        "label": 123,
    }
    result = _refuse(row)
    assert "label must be a string" in result.reason
