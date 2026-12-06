"""G40 kill: finite report refusal. This check is not a handover."""

rows = (
    {"report": True, "decision": False},
    {"report": True, "decision": True},
)

assert rows[0]["report"] == rows[1]["report"]
assert rows[0]["decision"] != rows[1]["decision"]


def fits(decode):
    return (
        decode(rows[0]["report"]) == rows[0]["decision"]
        and decode(rows[1]["report"]) == rows[1]["decision"]
    )


candidates = (
    lambda _b: False,
    lambda _b: True,
    lambda b: b,
    lambda b: (not b),
)

assert all(not fits(decode) for decode in candidates)
is_handover = False
assert is_handover is False
