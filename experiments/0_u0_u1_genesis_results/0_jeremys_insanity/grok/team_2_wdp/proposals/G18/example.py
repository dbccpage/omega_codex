"""G18. Kill. The two 151 records stay different records."""

ARCHIVE = {
    "label": "archive census 151, 0 remaining",
    "proved_lean": 114,
    "definition": 33,
    "admitted_primitive": 2,
    "source_record": 2,
    "remaining": 0,
}
LIVE = {
    "label": "live folder 151, 63 derived, 88 owed",
    "derived": 63,
    "owed": 88,
}

assert ARCHIVE["label"] != LIVE["label"]
assert ARCHIVE != LIVE
assert (
    ARCHIVE["proved_lean"]
    + ARCHIVE["definition"]
    + ARCHIVE["admitted_primitive"]
    + ARCHIVE["source_record"]
    + ARCHIVE["remaining"]
) == 151
assert LIVE["derived"] + LIVE["owed"] == 151
assert ARCHIVE["remaining"] != LIVE["owed"]


def identifies_the_two_records(left, right):
    return left == right or left["label"] == right["label"]


assert identifies_the_two_records(ARCHIVE, LIVE) is False
