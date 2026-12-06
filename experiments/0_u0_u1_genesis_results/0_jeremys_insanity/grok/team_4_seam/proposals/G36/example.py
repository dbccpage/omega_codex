"""G36 kill: a replay can verify while the terminal flag stays open.

This pair does not discharge OWE-4264.
"""

packet = {"verified": True, "terminal": "open"}

assert packet["verified"] is True
assert packet["terminal"] == "open"
assert packet["verified"] is True and packet["terminal"] == "open"
