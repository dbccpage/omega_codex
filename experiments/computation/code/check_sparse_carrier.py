"""Compare sparse-compiler colorings on the declared ports and the incident ports."""
from collections import Counter
from itertools import product

from experiments.computation.witnessed_difference_erasure.code.review_bridges_check import (
    compile_cnf_linear_sparse_py,
    count_monotone_nae3_exact,
    is_strictly_linear,
    require,
)


def compare(name, variables, clauses):
    ports, reports, pole = compile_cnf_linear_sparse_py(variables, clauses)
    require(is_strictly_linear(reports), f"{name}: malformed report family")
    total, models = count_monotone_nae3_exact(len(ports), reports)
    inputs = [ports.index(("root", "input", str(v))) for v in variables]
    expected = Counter()
    for bits in product((0, 1), repeat=len(inputs)):
        assignment = dict(zip(variables, bits))
        if all(any(assignment[v] == sign for v, sign in clause) for clause in clauses):
            for orientation in (0, 1):
                expected[bits, orientation] += 1
    decoded = Counter((tuple(m[i] ^ m[pole] for i in inputs), m[pole]) for m in models)
    require(decoded == expected, f"{name}: source assignment or orientation lost")

    used = sorted({i for report in reports for i in report})
    rank = {port: i for i, port in enumerate(used)}
    compact = [tuple(rank[p] for p in report) for report in reports]
    projected_total, projected = count_monotone_nae3_exact(len(used), compact)
    projections = Counter(tuple(m[i] for i in used) for m in models)
    projected_models = {tuple(m) for m in projected}
    extensions = 2 ** (len(ports) - len(used))
    require(len(projected_models) == len(projected) == projected_total,
            f"{name}: repeated or miscounted incident coloring")
    require(total == len(models) and projections == dict.fromkeys(projected_models, extensions),
            f"{name}: inconsistent extensions on the declared carrier")
    pinned = sum(m[pole] == 0 for m in models)
    print(f"{name}: {len(reports)} reports, {len(ports)} declared ports, {len(used)} incident, "
          f"{pinned} pinned, {total} unpinned, {projected_total} incident-only")
    return compact, Counter({bits: count for (bits, orientation), count in decoded.items()
                             if orientation == 0})


def main():
    x, y = (0, True), (1, True)
    no_inputs, _ = compare("empty conjunction", [], [])
    free_inputs, _ = compare("empty conjunction, two free inputs", [0, 1], [])
    require(no_inputs == free_inputs, "empty conjunction: incident reports differ")
    unit, _ = compare("x", [0], [[x]])
    free_y, _ = compare("x with free y", [0, 1], [[x]])
    require(unit == free_y, "unit clause: incident reports differ")
    compare("empty clause", [0, 1], [[]])
    compare("x or y", [0, 1], [[x, y]])
    compare("(y or not x) and x", [0, 1], [[y, (0, False)], [x]])
    compare("both signs of x", [0], [[x, (0, False)]])
    compare("contradictory units", [0], [[x], [(0, False)]])

    # Split on the shared literal x, keeping the same declared variables at each leaf.
    variables = [0, 1, 2]
    z = (2, True)
    _, parent = compare("(x or y) and (x or z)", variables, [[x, y], [x, z]])
    _, left = compare("first leaf: x", variables, [[x]])
    _, right = compare("second leaf: not x, y, z", variables, [[(0, False)], [y], [z]])
    _, unguarded = compare("second leaf without not x", variables, [[y], [z]])
    require(left + right == parent, "a source assignment has the wrong number of leaf owners")
    require(left + unguarded == parent + Counter({(1, 1, 1): 1}),
            "removing the side clause should count 111 twice")


if __name__ == "__main__":
    main()
