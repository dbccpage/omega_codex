"""G38 kill: the executor slot is empty.

No function in this packet executes CODA, Prime, or DDC.
"""

executor_slot = None

assert executor_slot is None
assert executor_slot != "CODA"
assert executor_slot != "Prime"
assert executor_slot != "DDC"
