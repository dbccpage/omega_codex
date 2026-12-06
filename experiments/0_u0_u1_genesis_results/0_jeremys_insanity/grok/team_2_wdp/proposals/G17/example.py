"""G17. One matrix point. Not an all-temperature theorem."""

POINT = {"L": 4, "M": 1, "r_num": 1, "r_den": 10, "scope": "one_point"}

assert 706440 == 4 * 21 * 841 * 10
assert 88305 * 8 == 706440
assert POINT["L"] == 4 and POINT["M"] == 1
assert POINT["r_num"] == 1 and POINT["r_den"] == 10
assert POINT["scope"] == "one_point"
assert POINT["scope"] != "all_temperatures"


def reads_as_all_temperatures(record):
    return record.get("scope") == "all_temperatures"


assert reads_as_all_temperatures(POINT) is False
