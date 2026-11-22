"""Replay transcript controls and compare every cell of a finite panel to Lean."""

from itertools import product
from pathlib import Path
import subprocess
import sys

from omegaone import accepts


def main():
    here = Path(__file__).resolve().parent
    left = {"scope": 0, "frame": [60, 62], "edge": [0, 1], "roster": [0, 1]}
    right = {**left, "edge": [1, 0]}
    assert accepts({"claim": "whole", "sheets": [left, right]})
    third = {**right, "roster": [0, 1, 2]}
    assert accepts({"claim": "edge", "sheets": [left, third]})
    assert not accepts({"claim": "whole", "sheets": [left, third]})
    mark = {"scope": 0, "frame": [60, 62]}
    assert accepts({"claim": "mark", "sheets": [mark, mark]})
    assert not accepts({"claim": "edge", "sheets": [mark, mark]})
    for bad in ({"scope": True}, {"frame": [60.0, 62]}, {"edge": "01"}, {"roster": False}):
        assert not accepts({"claim": "whole", "sheets": [left, {**right, **bad}]})
    duplicate = '{"claim":"mark","claim":"whole","sheets":[]}'
    result = subprocess.run([sys.executable, str(here / "omegaone.py")], input=duplicate,
                            capture_output=True, text=True)
    assert (result.returncode, result.stdout) == (1, "refused\n")

    sheets = []
    for scope, frame, edge, roster in product(
        [0, 1], [[60, 62], [62, 60]], [None, [0, 1], [1, 0], [0, 0], [1, 2]],
        [None, [], [0, 1], [1, 0, 1], [0, 1, 2]]
    ):
        sheet = {"scope": scope, "frame": frame}
        if edge is not None:
            sheet["edge"] = edge
        if roster is not None:
            sheet["roster"] = roster
        sheets.append(sheet)
    result = subprocess.run(["lake", "env", "lean", "--run", str(here / "replay.lean")],
                            cwd=here.parents[2], capture_output=True, text=True, check=True)
    rows = result.stdout.splitlines()
    assert len(rows) == 3 * len(sheets), "unexpected Lean output"
    checked = 0
    for row, (goal, lhs) in zip(rows, product(("mark", "edge", "whole"), sheets)):
        for symbol, rhs in zip(row, sheets, strict=True):
            actual = accepts({"claim": goal, "sheets": [lhs, rhs]})
            if symbol != ("1" if actual else "0"):
                raise AssertionError((goal, lhs, rhs, symbol, actual))
            checked += 1
    print(f"Python and Lean agree on {checked} typed judgments. Transcript and parser controls passed.")


if __name__ == "__main__":
    main()
