"""Mechanics control for crucible_test.py. NOT a research candidate.

It imports cos/sin and a fixed angle set, so a Stage 3 critic would reject it as
a bolted-on quantum rule. Its only purpose is to give the harness a positive
control: every check in the harness should return PASS (or WARN) on this file.
"""
import math

MOVES = ("u", "v")
ARITH = "float"
RULE_COUNT = 2
PARAMS = {"N": 7}
W = {"u": 1, "v": 2}
A_SET = (0.0, math.pi / 2)
B_SET = (math.pi / 4, -math.pi / 4)


def star(x, y):
    return tuple(x) + tuple(y)


def area(chain):
    return sum(i * W[m] for i, m in enumerate(chain))


def run_crucible(path_A, path_B):
    t_a = area(star(path_A, path_B))
    t_b = area(star(path_B, path_A))
    d = 2 * math.pi * (t_a - t_b) / PARAMS["N"]
    corr = {(x, y): math.cos(A_SET[x] - B_SET[y] - d) for x in (0, 1) for y in (0, 1)}
    marg = {(ag, s): 0.5 for ag in "AB" for s in (0, 1)}
    return {"tau_A": t_a, "tau_B": t_b, "delta": d, "marginals": marg,
            "correlations": corr, "quad": {"I": math.cos(d), "Q": math.sin(d)}}

