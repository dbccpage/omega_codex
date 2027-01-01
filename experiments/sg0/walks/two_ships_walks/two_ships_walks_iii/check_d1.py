#!/usr/bin/env python3
"""Exact integer checker for the Two Ships D1 separation experiment.

Companion to D1Separation.lean and spec.md in this directory.
Integer arithmetic only -- no floats anywhere.

Declared terms (see spec.md):
  reconstruction  s = (a1, a2, b1, b2), leg-split tick counts, all splits allowed
  report          p(s) = (a1+a2, b1+b2, (a1+a2)-(b1+b2))
  demand          d(s) = a1 - b1            (leg-1 clock difference at E)
  refined report  p*(s) = (p(s), d(s))

Checks:
  1. Enumeration at totals (10, 8): exactly 99 splits (11 x 9), and the
     demand ranges over every integer in [-8, 10].
  2. Witness pair x=(6,4,3,5), y=(4,6,5,3): p(x)=p(y), d(x)=+3, d(y)=-1.
  3. The positive-difference bit separates the pair, as does sign.
  4. The three splits x, y, z=(5,5,3,5) have the same report and distinct
     demands. Every Boolean assignment collides on two of the demands.
     Also, z and x share a sign and have distinct demands.
  5. d is a function of the refined report p* over the enumerated class,
     and is NOT a function of p: the single report (10, 8, +2) carries all
     19 values of d in [-8, 10].
  6. Negative control (equal-split restriction): over all splits with
     totals A, B <= 20 satisfying a2=a1 and b2=b1, 2*d = A - B holds
     without exception, so on that restricted class the demand is
     determined by the report. At totals (10, 8) the restricted class has
     exactly one member, (5,5,4,4), with d=+1.

Exit code 0 iff every check passes.
"""

import sys
from itertools import product


def report(s):
    a1, a2, b1, b2 = s
    return (a1 + a2, b1 + b2, (a1 + a2) - (b1 + b2))


def demand(s):
    a1, a2, b1, b2 = s
    return a1 - b1


def sign(n):
    return 1 if n > 0 else (-1 if n < 0 else 0)


def refined(s):
    return report(s), demand(s)


def main():
    failures = []

    def check(name, cond):
        print(("PASS" if cond else "FAIL"), name)
        if not cond:
            failures.append(name)

    # 1. Enumeration at totals (10, 8)
    splits = [(a1, 10 - a1, b1, 8 - b1) for a1 in range(11) for b1 in range(9)]
    check("enumeration count at totals (10,8) is 99", len(splits) == 99)
    values = sorted({demand(s) for s in splits})
    check("demand attains every integer in [-8,10]",
          values == list(range(-8, 11)))

    # 2. Witness pair
    x, y, z = (6, 4, 3, 5), (4, 6, 5, 3), (5, 5, 3, 5)
    check("p(x) = p(y) = (10, 8, +2)",
          report(x) == report(y) == (10, 8, 2))
    check("d(x) = +3 and d(y) = -1", demand(x) == 3 and demand(y) == -1)

    # 3. One bit separates this pair
    check("the bit d > 0 separates x and y", demand(x) > 0 >= demand(y))
    check("sign separates the pair: +1 vs -1",
          sign(demand(x)) == 1 and sign(demand(y)) == -1)

    # 4. The report and a Boolean supplement cannot recover three demands
    check("z shares report and sign with x but d(z)=+2 != +3",
          report(z) == report(x) and sign(demand(z)) == sign(demand(x))
          and demand(z) == 2 and demand(z) != demand(x))
    demands = [demand(s) for s in (x, y, z)]
    check("every Boolean assignment to x, y, z loses a distinct demand",
          report(x) == report(y) == report(z) and len(set(demands)) == 3
          and all(len(set(zip(bits, demands))) > len(set(bits))
                  for bits in product((False, True), repeat=len(demands))))

    # 5. Function-of checks over the enumerated class
    by_report = {}
    for s in splits:
        by_report.setdefault(report(s), set()).add(demand(s))
    check("projecting the refined report recovers d for each enumerated split",
          all(refined(s)[1] == demand(s) for s in splits))
    check("d is not a function of p: report (10,8,+2) carries all 19 values",
          by_report[(10, 8, 2)] == set(range(-8, 11)))

    # 6. Negative control: equal-split restriction a2=a1, b2=b1
    members = 0
    violations = 0
    for tot_a in range(21):
        for tot_b in range(21):
            for a1 in range(tot_a + 1):
                for b1 in range(tot_b + 1):
                    s = (a1, tot_a - a1, b1, tot_b - b1)
                    if s[1] == s[0] and s[3] == s[2]:
                        members += 1
                        if 2 * demand(s) != tot_a - tot_b:
                            violations += 1
    check("equal-split restriction: 2*d = A - B for all 121 members "
          "(totals <= 20)", members == 121 and violations == 0)
    restricted = [s for s in splits if s[1] == s[0] and s[3] == s[2]]
    check("restricted class at totals (10,8) is exactly [(5,5,4,4)], d=+1",
          restricted == [(5, 5, 4, 4)] and demand(restricted[0]) == 1)

    print()
    if failures:
        print("FAILED:", "; ".join(failures))
        return 1
    print("ALL CHECKS PASSED: 99 splits at totals (10,8); demand range "
          "[-8,10] fully attained; pair obstructed; one bit separates the "
          "pair and fails on the class; equal-split control determines d.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
