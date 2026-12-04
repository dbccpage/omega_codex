"""Replay the finite examples in the two U0 Round 9 records using exact arithmetic."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
SIGNS = (1, -1)
PAIRS = tuple(product(SIGNS, repeat=2))
SETTINGS = tuple(product(range(2), repeat=2))


def require(test, message):
    if not test:
        raise ValueError(message)


def check_table(rows, expected_score, support_count, recovers_agreement):
    for row in rows:
        require(sum(row) > 0 and min(row) >= 0, "probability weights")
        require(row[0] + row[1] == row[2] + row[3], "left marginal")
        require(row[0] + row[2] == row[1] + row[3], "right marginal")
    corrs = [Fraction(p - q - r + s, p + q + r + s) for p, q, r, s in rows]
    score = sum(corrs[:3]) - corrs[3]
    require(score == expected_score, "CHSH score")
    assignments = tuple(product(SIGNS, repeat=4))
    support = sum(all(rows[k][PAIRS.index((v[i], v[2+j]))] > 0
                      for k, (i, j) in enumerate(SETTINGS)) for v in assignments)
    require(support == support_count, "global assignments allowed by supports")
    for row in rows:
        for first in SIGNS:
            answers = {a == b for (a, b), w in zip(PAIRS, row) if a == first and w}
            require((len(answers) == 1) == recovers_agreement, "agreement after projection")
    print(f"S={score}, support assignments={support}, agreement recoverable={recovers_agreement}")


def multiply(left, right):
    """Pauli string with phase i**k, using XY=iZ, YZ=iX, ZX=iY."""
    phase, lhs = left
    exponent, rhs = right
    result = []
    phase += exponent
    for a, b in zip(lhs, rhs):
        if a == "I" or b == "I":
            result.append(b if a == "I" else a)
        elif a == b:
            result.append("I")
        else:
            phase += 1 if a+b in ("XY", "YZ", "ZX") else -1
            result.append(next(c for c in "XYZ" if c not in (a, b)))
    return phase % 4, "".join(result)


def main():
    source = (ROOT / "prompt_9a.md").read_text(encoding="utf-8")
    pattern = r"^\| \$A_(\d),B_(\d)\$ \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$"
    rows = [tuple(map(int, r)) for r in re.findall(pattern, source, re.M)]
    require([r[:2] for r in rows] == list(SETTINGS), "Round 9a table identity")
    rows = [r[2:] for r in rows]
    check_table(rows, Fraction(12, 5), 16, False)
    control = rows[:3] + [rows[0]]
    check_table(control, Fraction(6, 5), 16, False)
    law = {(x, x, y, y): Fraction(w, sum(rows[0])) for (x, y), w in zip(PAIRS, rows[0])}
    for row, (i, j) in zip(control, SETTINGS):
        for pair, weight in zip(PAIRS, row):
            require(sum(p for v, p in law.items() if (v[i], v[2+j]) == pair)
                    == Fraction(weight, sum(row)), "joint control law")
    require({a*b+a*d+c*b-c*d for a,c,b,d in product(SIGNS, repeat=4)} == {-2, 2},
            "deterministic joint bound")
    check_table([(1, 0, 0, 1)]*3 + [(0, 1, 1, 0)], 4, 0, True)
    # Bind the operator labels to the responder's actual square.
    source = (ROOT / "prompt_9.md").read_text(encoding="utf-8")
    square = []
    for line in source.splitlines():
        if line.startswith("|") and line.count("⊗") == 3:
            square.append([v.strip().replace("σ", "").upper().replace("⊗", "")
                           for v in line.strip("|").split("|")])
    require(len(square) == 3 and all(len(r)==3 for r in square), "Round 9 square")
    labels = [p for row in square for p in row]
    require(len(set(labels)) == 9 and all(re.fullmatch("[IXYZ]{2}", s) for s in labels), "operator labels")
    lines = square + list(zip(*square))
    parity = []
    for line in lines:
        ops = [(0, label) for label in line]
        for a,b in combinations(ops, 2):
            require(multiply(a,b) == multiply(b,a), "noncommuting context")
        phase, label = multiply(multiply(ops[0],ops[1]),ops[2])
        require(label=="II" and phase in (0,2), "non-scalar line product")
        parity.append(1 if phase==0 else -1)
    require(parity == [1,1,1,1,1,-1], "context signs")
    from math import prod
    count = sum(all(prod(vals[labels.index(x)] for x in line)==p for line,p in zip(lines,parity))
                for vals in product(SIGNS,repeat=9))
    require(count==0, "context-independent square assignment")
    print("Mermin square: six commuting triples, products +++++-, 0/512 assignments")


if __name__ == "__main__":
    main()
