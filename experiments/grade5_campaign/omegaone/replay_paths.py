"""Replay valid and malformed path receipts and compare finite decisions against Lean."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

from omega_paths import compare


ROOT = Path(__file__).resolve().parent
SYMBOL = {"equal": "e", "different": "d", "refused": "r"}


def sheet(scope, edge=None):
    record = {"scope": scope, "frame": [60, 62]}
    if edge is not None:
        record["edge"] = edge
    return record


def panels():
    a, b = sheet(7, [3, 8]), sheet(7, [8, 3])
    return [(a, b), (b, a), (a, sheet(7, [3, 13])), (a, sheet(8, [8, 3])), (a, sheet(7))]


def table():
    words = [list(w) for n in range(5) for w in product((3, 8, 13), repeat=n)]
    rows = []
    for left_sheet, right_sheet in panels():
        receipt = {"sheets": [left_sheet, right_sheet]}
        row = []
        for reading in ("endpoint", "history"):
            receipt["reading"] = reading
            for left in words:
                receipt["left"] = left
                for right in words:
                    receipt["right"] = right
                    row.append(SYMBOL[compare(receipt)])
        rows.append("".join(row))
    parallel = []
    for left_sheet, right_sheet in panels()[:2]:
        for reading in ("endpoint", "history"):
            for start in (3, 8):
                other = 8 if start == 3 else 3
                word = [start, other] * 17
                for i in range(33):
                    for j in range(i % 2, 33, 2):
                        packet = {"sheets": [left_sheet, right_sheet], "reading": reading,
                                  "left": word[:i + 1], "right": word[:j + 1]}
                        parallel.append(SYMBOL[compare(packet)])
    rows.append("".join(parallel))
    return ("\n".join(rows) + "\n").encode("ascii")


def check_controls(trip):
    variants = [
        (dict(trip, reading="endpoint"), "equal"),
        (trip, "different"),
        (dict(trip, right=trip["left"]), "equal"),
        (dict(trip, reading="unknown"), "refused"),
        (dict(trip, left=[3, 3, 3]), "refused"),
        (dict(trip, left=[8]), "refused"),
        (dict(trip, left=[]), "refused"),
        (dict(trip, left=[3, 13, 3]), "refused"),
        (dict(trip, left=[True]), "refused"),
        (dict(trip, sheets=[sheet(7), sheet(7)]), "refused"),
        ({k: v for k, v in trip.items() if k != "reading"}, "refused"),
        (dict(trip, extra="ignored?"), "refused"),
    ]
    for receipt, expected in variants:
        if compare(receipt) != expected:
            raise ValueError(f"control failed: {receipt!r}")
    raw = json.dumps(trip)
    duplicate = '{"reading":"endpoint",' + raw[1:]
    for wire, code, answer in [(raw, 0, "different"), (duplicate, 1, "refused"), ("[", 1, "refused")]:
        run = subprocess.run([sys.executable, str(ROOT / "omega_paths.py")], input=wire,
                             text=True, capture_output=True, check=False)
        if (run.returncode, run.stdout.strip()) != (code, answer):
            raise ValueError("command-line control failed")
    return len(variants) + 3


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-table", type=Path, help="output of lean --run replay_paths.lean")
    parser.add_argument("--python-only", action="store_true",
                        help="skip invoking lake env lean and verify only against replay_paths.sha256")
    args = parser.parse_args()
    trip = json.loads((ROOT / "roundtrip.json").read_text(encoding="utf-8"))
    controls = check_controls(trip)
    data = table()
    hex_digest = sha256(data).hexdigest()
    py_rows = data.decode("ascii").splitlines()
    if args.lean_table:
        lean = args.lean_table.read_text(encoding="ascii").splitlines()
        if py_rows != lean:
            raise SystemExit("Lean and Python decisions differ")
    elif not args.python_only:
        res = subprocess.run(
            ["lake", "env", "lean", "--run", str(ROOT / "replay_paths.lean")],
            cwd=ROOT.parents[2],
            capture_output=True,
            text=True,
            encoding="ascii",
            check=True,
        )
        lean = res.stdout.splitlines()
        if py_rows != lean:
            raise SystemExit("Lean and Python decisions differ")
    canonical = (ROOT / "replay_paths.sha256").read_text(encoding="ascii").split()[0]
    if hex_digest != canonical:
        raise SystemExit("decisions differ from the archived Lean replay")
    for name, panel in (("arbitrary inputs", "".join(py_rows[:-1])), ("valid parallel paths", py_rows[-1])):
        counts = Counter(panel)
        print(f"{name}: {len(panel)} decisions {dict(sorted(counts.items()))}")
    print(f"{controls} named controls passed.")
    print(f"SHA-256 {hex_digest}")


if __name__ == "__main__":
    main()
