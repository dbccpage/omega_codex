"""Replay one report-need obstruction from the values, not from a status flag.

The four papers reuse this pattern on different carriers. A true result here
does not identify those carriers with each other or with the Rust finite offers.
"""

from __future__ import annotations

import sys


def obstruction(report: dict, need: dict, left: str, right: str) -> bool:
    if left not in report or right not in report or left not in need or right not in need:
        raise KeyError("pair is outside the supplied report or need")
    return report[left] == report[right] and need[left] != need[right]


def postprocess_keeps_obstruction(
    report: dict, need: dict, left: str, right: str, encode
) -> bool:
    """An encoder of the old report leaves the need unchanged."""
    if not obstruction(report, need, left, right):
        return False
    encoded = {key: encode(value) for key, value in report.items()}
    return encoded[left] == encoded[right] and need[left] != need[right]


def repaired_by_status_flag(
    report: dict, need: dict, left: str, right: str, status_repaired: bool
) -> bool:
    """A status flag does not change the need, so it does not remove O."""
    del status_repaired
    return not obstruction(report, need, left, right)


def _refuse_missing_pair() -> None:
    try:
        obstruction({"a": 0}, {"a": 1}, "a", "b")
    except KeyError:
        return
    raise SystemExit("missing pair was accepted")


def _refuse_status_flag() -> None:
    report = {"x": "<>", "y": "<>"}
    need = {"x": True, "y": False}
    if repaired_by_status_flag(report, need, "x", "y", True):
        raise SystemExit("status flag cleared a live obstruction")
    if not postprocess_keeps_obstruction(report, need, "x", "y", lambda value: value):
        raise SystemExit("unchanged report was treated as a repair")
    changed_need = {"x": True, "y": True}
    if obstruction(report, changed_need, "x", "y"):
        raise SystemExit("equal needs were reported as an obstruction")


def main() -> int:
    _refuse_missing_pair()
    _refuse_status_flag()
    indexed_report = {"indexedX": "<>", "indexedY": "<>"}
    indexed_need = {"indexedX": (0, [False, True]), "indexedY": (0, [False])}
    if not obstruction(indexed_report, indexed_need, "indexedX", "indexedY"):
        raise SystemExit("indexed frame collision was not computed")
    print("PASS replay=3")
    return 0


if __name__ == "__main__":
    sys.exit(main())
