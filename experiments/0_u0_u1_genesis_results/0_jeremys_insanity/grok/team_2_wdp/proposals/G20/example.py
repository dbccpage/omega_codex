"""G20. Kill. A cut of two points has no cost field and no floor of 2."""

CUT = {"left": 0, "right": 1}

assert CUT["left"] != CUT["right"]
assert set(CUT) == {"left", "right"}
assert "cost" not in CUT


def derives_cost_floor_of_two(record):
    return "cost" in record and record["cost"] >= 2


assert derives_cost_floor_of_two(CUT) is False

SAME_CUT_COST_ZERO = {"left": 0, "right": 1, "cost": 0}
SAME_CUT_COST_TWO = {"left": 0, "right": 1, "cost": 2}
assert SAME_CUT_COST_ZERO["left"] == SAME_CUT_COST_TWO["left"]
assert SAME_CUT_COST_ZERO["right"] == SAME_CUT_COST_TWO["right"]
assert SAME_CUT_COST_ZERO["cost"] != SAME_CUT_COST_TWO["cost"]
assert derives_cost_floor_of_two(SAME_CUT_COST_ZERO) is False
