"""REFERENCE CHECKER, used only by tests. Not a second engine: it recomputes the
defect and the dual conditions from the definitions so tests have an oracle that
does not share code with the Rust host."""
from fractions import Fraction as F


def defect(problem, section):
    index = {v: i for i, v in enumerate(problem["vertices"])}
    x = [F(s) for s in section]
    return sum((F(e["weight"]) * abs(F(c) - (x[index[e["v"]]] - x[index[e["u"]]]))
                for e, c in zip(problem["edges"], problem["claims"])), F(0))


def dual_ok(problem, section, dual):
    index = {v: i for i, v in enumerate(problem["vertices"])}
    x, z = [F(s) for s in section], [F(q) for q in dual]
    div = [F(0)] * len(x)
    pairing = F(0)
    for e, c, q in zip(problem["edges"], problem["claims"], z):
        u, v = index[e["u"]], index[e["v"]]
        div[u] -= q
        div[v] += q
        pairing += q * (F(c) - (x[v] - x[u]))
        if abs(q) > F(e["weight"]):
            return False
    return not any(div) and pairing == defect(problem, section)
