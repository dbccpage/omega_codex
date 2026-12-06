table = (
    {"report": False, "decision": False},
    {"report": False, "decision": True},
)

assert table[0]["report"] == table[1]["report"]
assert table[0]["decision"] != table[1]["decision"]


def report_determines_decision(rows):
    seen = {}
    for row in rows:
        report = row["report"]
        decision = row["decision"]
        if report in seen and seen[report] != decision:
            return False
        seen[report] = decision
    return True


assert report_determines_decision(table) is False
