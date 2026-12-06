"""G16. Horizon-two class count, not a minimum number of fields."""

import math

CLASSES = 1 + 15 + 495 + 4 * math.comb(22, 4)
RECORD = {
    "max_terms": 3,
    "max_count": 4,
    "horizon": 2,
    "classes": CLASSES,
}

assert CLASSES == 29771
assert RECORD["horizon"] == 2
assert RECORD["classes"] == 29771
assert "min_fields" not in RECORD
assert "minimum_number_of_fields" not in RECORD


def reads_as_minimum_number_of_fields(record):
    return "minimum_number_of_fields" in record or "min_fields" in record


assert reads_as_minimum_number_of_fields(RECORD) is False
