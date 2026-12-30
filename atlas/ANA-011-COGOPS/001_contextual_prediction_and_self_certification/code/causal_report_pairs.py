"""Two finite pairs where a causal report does not determine a causal answer.

Exact replay of Benander, "Causality from Indexed Information States"
(December 2026 draft), Section 7, Propositions 4 and 5(i), in the language of
Section 3: a report map, a target question, and a witness pair with equal
reports and different answers.

A model is an ordered list of mechanisms over independent fair background bits.
Intervening on a variable replaces its own mechanism and nothing else. A
counterfactual is abduction, action, prediction. All weights are Fractions.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from typing import Callable, Mapping

HALF = Q(1, 2)


@dataclass(frozen=True)
class Model:
    name: str
    background: tuple[str, ...]
    mechanisms: tuple[tuple[str, Callable[[Mapping[str, int]], int]], ...]

    def run(self, noise, settings=None):
        """Evaluate every mechanism in order, with settings overriding their own."""
        settings, values = settings or {}, dict(noise)
        for variable, mechanism in self.mechanisms:
            values[variable] = settings.get(variable, mechanism(values))
        return values

    def worlds(self):
        for bits in product((0, 1), repeat=len(self.background)):
            yield dict(zip(self.background, bits)), HALF ** len(bits)


def table(model, variables, settings=None):
    """Joint law of the named variables, optionally after an intervention."""
    law = {}
    for noise, weight in model.worlds():
        values = model.run(noise, settings)
        key = tuple(values[v] for v in variables)
        law[key] = law.get(key, Q(0)) + weight
    return law


def counterfactual(model, variable, settings, evidence):
    """Law of `variable` under `settings`, given factual `evidence`."""
    law, mass = {}, Q(0)
    for noise, weight in model.worlds():
        factual = model.run(noise)
        if any(factual[k] != v for k, v in evidence.items()):
            continue
        mass += weight
        answer = model.run(noise, settings)[variable]
        law[answer] = law.get(answer, Q(0)) + weight
    if mass == 0:
        raise ValueError("evidence has probability zero")
    return {k: v / mass for k, v in law.items()}


A_TO_B = Model("B copies A", ("U",), (("A", lambda v: v["U"]), ("B", lambda v: v["A"])))
B_TO_A = Model("A copies B", ("U",), (("B", lambda v: v["U"]), ("A", lambda v: v["B"])))
Y_IS_U = Model("Y = U", ("X0", "U"), (("X", lambda v: v["X0"]), ("Y", lambda v: v["U"])))
Y_IS_XOR = Model("Y = X xor U", ("X0", "U"), (("X", lambda v: v["X0"]), ("Y", lambda v: v["X"] ^ v["U"])))


def observational_report(m):
    return table(m, ("A", "B"))


def intervention_target(m):
    """What is B after A is set to 0?"""
    return table(m, ("B",), {"A": 0})


def two_rung_report(m):
    """The observed table and every single-variable intervention table on (X, Y)."""
    report = {"observed": table(m, ("X", "Y"))}
    for variable in ("X", "Y"):
        for value in (0, 1):
            report[f"do({variable}={value})"] = table(m, ("X", "Y"), {variable: value})
    return report


def counterfactual_target(m):
    """Given X=0 and Y=0, what would Y have been had X been 1?"""
    return counterfactual(m, "Y", {"X": 1}, {"X": 0, "Y": 0})


@dataclass(frozen=True)
class Pair:
    left: Model
    right: Model
    report: Callable
    target: Callable
    added: Mapping[str, Callable]

    def is_witness(self):
        """Equal reports and different answers: no reader of the report decides."""
        return self.report(self.left) == self.report(self.right) and self.target(self.left) != self.target(self.right)

    def separating(self):
        """Which added pieces of information tell the two models apart."""
        return tuple(n for n, extra in self.added.items() if extra(self.left) != extra(self.right))


DIRECTION = Pair(A_TO_B, B_TO_A, observational_report, intervention_target, {
    "which variable reads the other": lambda m: tuple(v for v, _ in m.mechanisms),
    "table of (A,B) after setting A": lambda m: table(m, ("A", "B"), {"A": 0}),
    "marginal of the background bit": lambda m: table(m, ("U",)),
})
BACKGROUND = Pair(Y_IS_U, Y_IS_XOR, two_rung_report, counterfactual_target, {
    "joint table of (X,U,Y)": lambda m: table(m, ("X", "U", "Y")),
    "Y as a function of (X,U)": lambda m: tuple(m.run({"X0": x, "U": u})["Y"] for x, u in product((0, 1), repeat=2)),
    "table of (X,U)": lambda m: table(m, ("X", "U")),
    "table of (U,Y)": lambda m: table(m, ("U", "Y")),
})
