"""G37 kill: OWE-4264 and NoTotalDecider are two records.

A supplied NoTotalDecider hypothesis is not a hash replay.
"""

records = {
    "OWE-4264": "open replay obligation",
    "NoTotalDecider": "supplied hypothesis",
}

assert records["OWE-4264"] != records["NoTotalDecider"]
assert records["NoTotalDecider"] != "hash replay"
