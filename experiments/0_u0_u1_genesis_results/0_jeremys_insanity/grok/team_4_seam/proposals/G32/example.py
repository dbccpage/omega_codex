"""G32. Evaluation is true on both rows. Authorization flips."""

rows = (
    {"evaluation": True, "authorization": True},
    {"evaluation": True, "authorization": False},
)

assert rows[0]["evaluation"] is True
assert rows[1]["evaluation"] is True
assert rows[0]["authorization"] is True
assert rows[1]["authorization"] is False
assert rows[0]["authorization"] != rows[1]["authorization"]


def admits_authorization_function(table):
    seen = {}
    for row in table:
        key = row["evaluation"]
        value = row["authorization"]
        if key in seen and seen[key] != value:
            return False
        seen[key] = value
    return True


assert not admits_authorization_function(rows)

for candidate in (lambda _evaluation: True, lambda _evaluation: False, lambda bit: bit, lambda bit: not bit):
    assert not all(candidate(row["evaluation"]) == row["authorization"] for row in rows)
