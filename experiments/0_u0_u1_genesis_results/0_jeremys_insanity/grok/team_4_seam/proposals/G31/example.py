"""G31. Two-row table: same report, opposite Bool decisions, no function."""

rows = (
    {"carrier": 0, "report": True, "decision": True},
    {"carrier": 1, "report": True, "decision": False},
)

assert rows[0]["carrier"] != rows[1]["carrier"]
assert rows[0]["report"] == rows[1]["report"]
assert rows[0]["decision"] != rows[1]["decision"]
assert rows[0]["decision"] is True
assert rows[1]["decision"] is False


def admits_report_function(table):
    seen = {}
    for row in table:
        key = row["report"]
        value = row["decision"]
        if key in seen and seen[key] != value:
            return False
        seen[key] = value
    return True


assert not admits_report_function(rows)

for candidate in (lambda _report: True, lambda _report: False, lambda report: report, lambda report: not report):
    assert not all(candidate(row["report"]) == row["decision"] for row in rows)
