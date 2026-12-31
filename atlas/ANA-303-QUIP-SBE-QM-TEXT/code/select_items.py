"""Pick a balanced, repeatable item file for `omega-v0 quip-pilot` from CLAMBER.

Usage: python select_items.py clamber_benchmark.jsonl items.tsv [per_ambiguous] [salt]

The benchmark repository states no licence, so its questions are not committed
here. Get the file from https://github.com/zt991211/CLAMBER.
Each ambiguous kind gives `per_ambiguous` items. Clear items match that total.
"""

import collections
import hashlib
import json
import sys


def select(rows, per_ambiguous, salt):
    cells = collections.defaultdict(list)
    for i, r in enumerate(rows):
        cells[(r["subclass"], int(r["require_clarification"]))].append(i)
    order = lambda i: hashlib.sha256(f"{salt}:{i}".encode()).hexdigest()
    ambiguous = sorted(k for k in cells if k[1] == 1)
    paired = sorted(k for k in cells if k[1] == 0 and k[0] != "none")
    want = {k: per_ambiguous for k in ambiguous + paired}
    want[("none", 0)] = per_ambiguous * (len(ambiguous) - len(paired))
    chosen = []
    for cell, n in sorted(want.items()):
        if len(cells[cell]) < n:
            raise SystemExit(f"cell {cell} has only {len(cells[cell])} items")
        chosen += sorted(cells[cell], key=order)[:n]
    return sorted(chosen, key=order)


def main(argv):
    source, target = argv[1:3]
    per, salt = int(argv[3]) if len(argv) > 3 else 3, argv[4] if len(argv) > 4 else "quip-pilot-v1"
    rows = [json.loads(line) for line in open(source, encoding="utf-8")]
    rows = [json.loads(r) if isinstance(r, str) else r for r in rows]
    flat = lambda s: " ".join((s or "").split())
    with open(target, "w", encoding="utf-8", newline="\n") as out:
        for i in select(rows, per, salt):
            r = rows[i]
            print(i, r["require_clarification"], r["subclass"], flat(r["question"]), flat(r["context"]), sep="\t", file=out)


if __name__ == "__main__":
    main(sys.argv)
