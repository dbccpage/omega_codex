"""One finite instance of a coherent-extension question over refinements.

Benander, "Causality from Indexed Information States" (December 2026 draft),
Section 8.1, leaves open whether the joint distribution Fine's theorem supplies
for a CHSH-compatible table extends coherently across refinements. This module
fixes a finite version of that question and decides it for one instance.

Terms of the instance
  root index        attributes A0, A1, B0, B1, each -1 or +1; the stated tables
                    are the four pairs (Ai, Bj).
  refinement C      records one further sign c; the stated tables are the four
                    pairs (Ai, Bj) together with c.
  refinement D      the same with a different sign d.
  no index          states c and d together, or A0 with A1, or B0 with B1.
  valuations        at the root, all 16 sign assignments; at a refinement, all
                    32 assignments of the root attributes and its own record.
  transport rule    the root measure is the image of each refined measure under
                    forgetting the record. No probability is conditioned away.

Separate feasibility asks for a measure at each index with that index's tables.
Joint feasibility asks for one coherent family. For these three indices a family
exists exactly when one measure on the 64 assignments of (A0,A1,B0,B1,C,D) has
all stated tables as marginals: glue the two refined measures over the shared
root measure as conditionally independent given the root assignment.

Infeasibility uses the exact simplex and independent checker of ANA-011/001.
``contextuality_lp.py`` beside this file is a byte-for-byte copy of that paper's
module, so the certificate replays from this package alone. ``CHECKER_SHA256``
pins the copy.
"""
from __future__ import annotations

from fractions import Fraction as Q
from itertools import product

from contextuality_lp import CertifiedInfeasible, solve_standard, verify_infeasible, verify_standard

CHECKER_SOURCE = "ANA-011/001 code/contextuality_lp.py"
CHECKER_SHA256 = "75748fabf04ff764d666be25e2eafe1b7f330c6fb03986632640f32a647ba9cc"
SIGNS = (-1, 1)
ROOT = ("A0", "A1", "B0", "B1")
PAIRS = tuple((a, b) for a in ("A0", "A1") for b in ("B0", "B1"))
# Correlator of each pair given the recorded sign s is s times this pattern.
ALIGNED = {("A0", "B0"): 1, ("A0", "B1"): 1, ("A1", "B0"): 1, ("A1", "B1"): 1}
OPPOSED = {("A0", "B0"): 1, ("A0", "B1"): 1, ("A1", "B0"): -1, ("A1", "B1"): -1}


def root_tables():
    """Four uniform pair tables: every correlator is zero, so all CHSH scores are."""
    return {pair: {key: Q(1, 4) for key in product(SIGNS, repeat=2)} for pair in PAIRS}


def refined_tables(record, pattern):
    """Tables on (Ai, Bj, record): a fair sign s, then a uniform pair with ab = s * pattern."""
    return {(*pair, record): {
        (a, b, s): Q(1 + s * a * b * pattern[pair], 8) for a, b, s in product(SIGNS, repeat=3)}
        for pair in PAIRS}


def marginal(table, keep):
    out = {}
    for key, weight in table.items():
        short = tuple(key[i] for i in keep)
        out[short] = out.get(short, Q(0)) + weight
    return out


def chsh_scores(tables):
    """All eight signed CHSH scores of four pair tables."""
    e = [sum(a * b * w for (a, b), w in tables[pair].items()) for pair in PAIRS]
    return tuple(s * (sum(e) - 2 * e[k]) for k in range(4) for s in SIGNS)


def system(variables, tables):
    """Rows of the marginal system over all sign assignments of the variables."""
    columns = list(product(SIGNS, repeat=len(variables)))
    rows, rhs = [], []
    for context, table in tables.items():
        index = [variables.index(v) for v in context]
        for key, weight in table.items():
            rows.append(tuple(Q(tuple(c[i] for i in index) == key) for c in columns))
            rhs.append(weight)
    return columns, tuple(rows), tuple(rhs)


def decide(variables, tables):
    """('FEASIBLE', measure) or ('INFEASIBLE', certificate), each replayed."""
    columns, rows, rhs = system(variables, tables)
    costs = (Q(0),) * len(columns)
    try:
        solution = solve_standard(costs, rows, rhs)
    except CertifiedInfeasible as refusal:
        if not verify_infeasible(costs, rows, rhs, refusal.certificate):
            raise ArithmeticError("infeasibility witness failed its replay") from refusal
        return "INFEASIBLE", refusal.certificate
    if not verify_standard(costs, rows, rhs, solution):
        raise ArithmeticError("feasible measure failed its replay")
    return "FEASIBLE", {c: w for c, w in zip(columns, solution.primal) if w}


def instance(second_pattern):
    c, d = refined_tables("C", ALIGNED), refined_tables("D", second_pattern)
    return {
        "root": decide(ROOT, root_tables()),
        "C": decide((*ROOT, "C"), c),
        "D": decide((*ROOT, "D"), d),
        "joint": decide((*ROOT, "C", "D"), {**root_tables(), **c, **d}),
    }


def hand_certificate():
    """A short infeasibility witness, readable without the solver.

    Table C forces A0*A1 = 1 almost surely and table D forces A0*A1 = -1. For
    signs, 2 - c*A0*B0 - c*A1*B0 >= 1 - A0*A1 and
    2 - d*A0*B0 + d*A1*B0 >= 1 + A0*A1. The left sides add to at least 2 at every
    assignment, while the stated tables give both of them mean zero.
    """
    columns, rows, rhs = system((*ROOT, "C", "D"), {
        **refined_tables("C", ALIGNED), **refined_tables("D", OPPOSED)})
    coefficient = {}
    for record, pattern in (("C", ALIGNED), ("D", OPPOSED)):
        for pair in (("A0", "B0"), ("A1", "B0")):
            for a, b, s in product(SIGNS, repeat=3):
                # Per-table share of the inequality, less half of the constant 2.
                coefficient[(*pair, record), (a, b, s)] = Q(1 - s * a * b * pattern[pair]) - Q(1, 2)
    keys = [(context, key) for record, pattern in (("C", ALIGNED), ("D", OPPOSED))
            for context, table in refined_tables(record, pattern).items() for key in table]
    y = tuple(coefficient.get(k, Q(0)) for k in keys)
    slack = tuple(sum(yi * row[j] for yi, row in zip(y, rows)) for j in range(len(columns)))
    value = sum(yi * b for yi, b in zip(y, rhs))
    return min(slack), value


if __name__ == "__main__":
    for name, pattern in (("conflicting refinements", OPPOSED), ("control: matching refinements", ALIGNED)):
        print(name, {k: v[0] for k, v in instance(pattern).items()})
    print("hand certificate (min over assignments, value on tables):", hand_certificate())
