"""Exact double-slit complementarity, dilation, dephasing, and eraser marginals.

Witnessed [Python]. AuthorityEffect: None. DS-05, DS-06, and DS-07 are
non-establishments: the screen polynomial does not decide them.
"""

from __future__ import annotations

import importlib.util
from fractions import Fraction
from pathlib import Path


def _carriers():
    if __package__:
        from python import exact_carriers

        return exact_carriers
    import sys

    spec = importlib.util.spec_from_file_location(
        "tfqm_exact_carriers", Path(__file__).with_name("exact_carriers.py")
    )
    if spec is None or spec.loader is None:
        raise ImportError("exact_carriers.py is missing beside this control")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


_carriers_mod = _carriers()
Mat = _carriers_mod.Mat
identity = _carriers_mod.identity
mat_add = _carriers_mod.mat_add
mat_mul = _carriers_mod.mat_mul
mat_scale = _carriers_mod.mat_scale
mat_sub = _carriers_mod.mat_sub
mat_transpose = _carriers_mod.mat_transpose
require_non_bool_int = _carriers_mod.require_non_bool_int
require_rational = _carriers_mod.require_rational

NON_ESTABLISHMENTS = {
    "DS-05": "The overlap formula has no consciousness parameter; a physical scatterer enters as the same detector overlap.",
    "DS-06": "A screen distribution reproduced by a simulation does not separate that simulation from an unsimulated run.",
    "DS-07": "Writing the amplitude as a sum does not establish that the summands are worlds.",
}


def cleared_duality(w1: int, w2: int, weight: int, coherence: int) -> tuple[int, int, int]:
    """Integer split ``4*w1*w2*g + (W*W - 4*w1*w2*g) = W*W``."""
    left = require_non_bool_int(w1, "w1")
    right = require_non_bool_int(w2, "w2")
    total = require_non_bool_int(weight, "W")
    marker = require_non_bool_int(coherence, "g")
    visibility = 4 * left * right * marker
    mass = total * total
    distinguishability = mass - visibility
    return (visibility, distinguishability, mass)


def complementarity_squares(
    w1: int | Fraction,
    w2: int | Fraction,
    coherence_sq: int | Fraction = 1,
) -> tuple[Fraction, Fraction]:
    """Return ``(V², D²)`` for priors ``w1, w2`` and coherence square ``γ²``."""
    left = require_rational(w1, "w1")
    right = require_rational(w2, "w2")
    marker = require_rational(coherence_sq, "gamma2")
    total = left + right
    if total == 0:
        raise ZeroDivisionError("prior mass is zero")
    visibility = 4 * left * right * marker / (total * total)
    return (visibility, 1 - visibility)


def mixed_detector_gap(
    w1: int | Fraction,
    w2: int | Fraction,
    coherence_sq: int | Fraction = 1,
    visibility_scale: int | Fraction = Fraction(1, 4),
) -> dict[str, Fraction]:
    """Keep ``D²`` and scale ``V²``. The deficit against 1 is the strict gap."""
    visibility, distinguishability = complementarity_squares(w1, w2, coherence_sq)
    scale = require_rational(visibility_scale, "visibility_scale")
    attenuated = scale * visibility
    retained = attenuated + distinguishability
    return {
        "pure_visibility": visibility,
        "pure_distinguishability": distinguishability,
        "attenuated_visibility": attenuated,
        "retained_sum": retained,
        "gap": 1 - retained,
    }


def dilation_block() -> Mat:
    """``U = I₂ ⊕ (1/5)[[3, -4], [4, 3]]`` on system-ready then environment."""
    ready = identity(2)
    turn = mat_scale(
        Fraction(1, 5),
        (
            (Fraction(3), Fraction(-4)),
            (Fraction(4), Fraction(3)),
        ),
    )
    top = tuple(ready[row] + (Fraction(0), Fraction(0)) for row in range(2))
    bottom = tuple((Fraction(0), Fraction(0)) + turn[row] for row in range(2))
    return top + bottom


def dilation_is_orthogonal(operator: Mat | None = None) -> bool:
    """Real orthogonality ``U Uᵀ = I``."""
    matrix = dilation_block() if operator is None else operator
    return mat_mul(matrix, mat_transpose(matrix)) == identity(len(matrix))


def kraus_operators() -> tuple[Mat, Mat]:
    """Diagonal Kraus pair of the environment rotation, ``K0 = diag(1, 3/5)``, ``K1 = diag(0, 4/5)``."""
    k0 = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(3, 5)))
    k1 = ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(4, 5)))
    return (k0, k1)


def projector_state() -> Mat:
    """Pure projector onto ``(|0> + |1>) / √2``, written with rational entries ``1/2``."""
    half = Fraction(1, 2)
    return ((half, half), (half, half))


def kraus_step(state: Mat, operators: tuple[Mat, ...] | None = None) -> Mat:
    """One completely-positive step ``Σ K ρ Kᵀ``."""
    pair = kraus_operators() if operators is None else operators
    acc = mat_scale(0, state)
    for operator in pair:
        acc = mat_add(acc, mat_mul(mat_mul(operator, state), mat_transpose(operator)))
    return acc


def dephasing_off_diagonals(steps: int = 3) -> tuple[Fraction, ...]:
    """Off-diagonal entry after each of ``steps`` Kraus applications, starting from ``1/2``."""
    count = require_non_bool_int(steps, "steps")
    if count < 0:
        raise ValueError("steps must be non-negative")
    state = projector_state()
    found: list[Fraction] = []
    for _ in range(count):
        state = kraus_step(state)
        found.append(state[0][1])
    return tuple(found)


def interference_visibility_square(
    w1: int | Fraction,
    w2: int | Fraction,
    coherence_sq: int | Fraction,
) -> Fraction:
    """Visibility square from the interference weight ``4 w1 w2 g / W^2``."""
    left = require_rational(w1, "w1")
    right = require_rational(w2, "w2")
    marker = require_rational(coherence_sq, "gamma2")
    total = left + right
    if total == 0:
        raise ZeroDivisionError("prior mass is zero")
    return 4 * left * right * marker / (total * total)


def diagonal_trace_norm(diag: tuple[Fraction, Fraction]) -> Fraction:
    """Trace norm of a real diagonal matrix: the sum of absolute eigenvalues."""
    first, second = diag
    return abs(require_rational(first, "d0")) + abs(require_rational(second, "d1"))


def controlled_phase_flip_gap(
    w1: int | Fraction,
    w2: int | Fraction,
    detector_diag: tuple[Fraction, Fraction] = (Fraction(3, 4), Fraction(1, 4)),
) -> dict[str, Fraction]:
    """Mixed detector: visibility from the interference factor, distinguishability from the trace norm.

    ``detector_diag`` is ``diag(p, q)`` with trace one. A controlled phase flip
    multiplies the path cross term by ``Tr(rho Z) = p - q`` and leaves a
    Z-diagonal state fixed, so the two conditional detector states are that
    same state. ``V^2`` uses coherence square ``(p - q)^2``. ``D`` is
    ``||w1 rho - w2 rho||_1 / (w1 + w2)``, not ``1 - V^2``.
    """
    left = require_rational(w1, "w1")
    right = require_rational(w2, "w2")
    population, partner = detector_diag
    population = require_rational(population, "p")
    partner = require_rational(partner, "q")
    if population + partner != 1:
        raise ValueError("detector diagonal must have trace one")
    if population < 0 or partner < 0:
        raise ValueError("detector populations must be nonnegative")
    total = left + right
    if total == 0:
        raise ZeroDivisionError("prior mass is zero")
    phase_factor = population - partner
    visibility = interference_visibility_square(left, right, phase_factor * phase_factor)
    raw_norm = diagonal_trace_norm(((left - right) * population, (left - right) * partner))
    distinguishability = raw_norm / total
    distinguishability_square = distinguishability * distinguishability
    retained = visibility + distinguishability_square
    return {
        "phase_factor": phase_factor,
        "coherence_square": phase_factor * phase_factor,
        "visibility_square": visibility,
        "distinguishability": distinguishability,
        "distinguishability_square": distinguishability_square,
        "trace_norm": raw_norm,
        "sum": retained,
        "gap": 1 - retained,
    }


def eraser_marginals(amplitude: int | Fraction, partner: int | Fraction, phase: int | Fraction) -> dict[str, Fraction]:
    """Which-path eraser pair and the flat unconditioned weight.

    ``(a + p b)² + (a - p b)² = 2 (a² + p² b²)``. The right-hand factor
    ``a² + p² b²`` is ``f_U``.
    """
    left = require_rational(amplitude, "a")
    right = require_rational(partner, "b")
    marker = require_rational(phase, "p")
    plus = (left + marker * right) ** 2
    minus = (left - marker * right) ** 2
    flat = left * left + (marker * marker) * (right * right)
    return {"plus": plus, "minus": minus, "f_u": flat, "sum": plus + minus}


def eraser_unconditional(
    amplitude: int | Fraction,
    partner: int | Fraction,
    phase: int | Fraction,
    outcome_probability: int | Fraction = Fraction(1, 2),
) -> dict[str, Fraction]:
    """Weight each conditional intensity by an outcome probability.

    ``q I_+ + (1 - q) I_-``. ``eraser_marginals_sum_flat`` says
    ``I_+ + I_- = 2 f_U`` for every integer triple. The equiprobable weight
    ``q = 1/2`` is an extra input. Under that input the unconditional weight
    equals ``f_U``.
    """
    report = eraser_marginals(amplitude, partner, phase)
    weight = require_rational(outcome_probability, "q")
    unconditional = weight * report["plus"] + (1 - weight) * report["minus"]
    return {
        "plus": report["plus"],
        "minus": report["minus"],
        "f_u": report["f_u"],
        "sum": report["sum"],
        "outcome_probability": weight,
        "unconditional": unconditional,
    }


def sorkin_i3(
    p1: int | Fraction,
    p2: int | Fraction,
    p3: int | Fraction,
    p12: int | Fraction,
    p13: int | Fraction,
    p23: int | Fraction,
    p123: int | Fraction,
) -> Fraction:
    """Third-order interference polynomial. Exclusive classical additivity gives 0."""
    return (
        require_rational(p123, "p123")
        - require_rational(p12, "p12")
        - require_rational(p13, "p13")
        - require_rational(p23, "p23")
        + require_rational(p1, "p1")
        + require_rational(p2, "p2")
        + require_rational(p3, "p3")
    )


def non_establishment(tag: str) -> dict[str, str]:
    """Return the typed non-establishment for ``DS-05``, ``DS-06``, or ``DS-07``."""
    if isinstance(tag, bool) or not isinstance(tag, str):
        raise TypeError(f"tag must be str, got {type(tag).__name__}")
    if tag not in NON_ESTABLISHMENTS:
        raise ValueError(f"unknown non-establishment tag: {tag}")
    return {"id": tag, "status": "non-establishment", "statement": NON_ESTABLISHMENTS[tag]}


def evaluate_double_slit() -> dict[str, object]:
    """Run the slit witnesses. ``ok`` is false when a checked relation fails."""
    equal = complementarity_squares(Fraction(1, 2), Fraction(1, 2), 1)
    unequal = complementarity_squares(Fraction(9, 10), Fraction(1, 10), 1)
    cleared = cleared_duality(9, 1, 10, 1)
    gap = mixed_detector_gap(Fraction(9, 10), Fraction(1, 10), 1, Fraction(1, 4))
    eraser = eraser_marginals(1, 1, 1)
    offs = dephasing_off_diagonals(3)
    failures: list[str] = []
    if equal != (Fraction(1), Fraction(0)):
        failures.append("equal priors")
    if unequal != (Fraction(9, 25), Fraction(16, 25)):
        failures.append("unequal priors")
    if cleared != (36, 64, 100) or cleared[0] + cleared[1] != cleared[2]:
        failures.append("cleared duality")
    if gap["gap"] != Fraction(27, 100) or gap["retained_sum"] >= 1:
        failures.append("mixed gap")
    if not dilation_is_orthogonal():
        failures.append("dilation")
    if offs != (Fraction(3, 10), Fraction(9, 50), Fraction(27, 250)):
        failures.append("dephasing")
    if eraser["sum"] != 2 * eraser["f_u"] or eraser["plus"] != 4 or eraser["minus"] != 0:
        failures.append("eraser")
    if mat_sub(dilation_block(), dilation_block()) != mat_scale(0, dilation_block()):
        failures.append("zero")
    return {
        "receipt": "double_slit_complementarity",
        "AuthorityEffect": "None",
        "ok": not failures,
        "failures": failures,
        "equal_priors": equal,
        "unequal_priors": unequal,
        "cleared": cleared,
        "gap": gap,
        "eraser": eraser,
        "off_diagonals": offs,
        "non_establishments": tuple(non_establishment(tag)["id"] for tag in ("DS-05", "DS-06", "DS-07")),
    }


def main() -> int:
    report = evaluate_double_slit()
    cleared = report["cleared"]
    print(
        "receipt=double_slit_complementarity"
        f" ok={report['ok']}"
        f" cleared={cleared[0]}+{cleared[1]}={cleared[2]}"
        " AuthorityEffect=None"
    )
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
