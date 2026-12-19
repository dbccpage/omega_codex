"""WDP algebraic generator: Leibniz commutator, power family, and a rational Bell bound.

Witnessed [Python]. AuthorityEffect: None. The product rule supplies no clock.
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
commutator = _carriers_mod.commutator
mat_add = _carriers_mod.mat_add
mat_mul = _carriers_mod.mat_mul
mat_sub = _carriers_mod.mat_sub
require_non_bool_int = _carriers_mod.require_non_bool_int
require_rational = _carriers_mod.require_rational


def quarter_turn() -> Mat:
    """Planar quarter-turn ``J(x, y) = (-y, x)``. Then ``J² = -I``."""
    return (
        (Fraction(0), Fraction(-1)),
        (Fraction(1), Fraction(0)),
    )


def leibniz_defect(generator: Mat, left: Mat, right: Mat) -> Mat:
    """``δ(AB) - δ(A)B - Aδ(B)``. The zero matrix is the product rule."""
    product = mat_mul(left, right)
    derived = commutator(generator, product)
    expanded = mat_add(
        mat_mul(commutator(generator, left), right),
        mat_mul(left, commutator(generator, right)),
    )
    return mat_sub(derived, expanded)


def leibniz_holds(generator: Mat, left: Mat, right: Mat) -> bool:
    width = len(generator)
    zero = tuple(tuple(Fraction(0) for _ in range(width)) for _ in range(width))
    return leibniz_defect(generator, left, right) == zero


def power_family_defect(exponent: int) -> int:
    """``3^p + 4^p - 5^p``. Zero only selects the checked exponent, not a unique readout."""
    power = require_non_bool_int(exponent, "exponent")
    if power < 0:
        raise ValueError("exponent must be non-negative")
    return 3**power + 4**power - 5**power


def exponent_selects_two(exponents: tuple[int, ...] = (1, 2, 3, 4)) -> dict[int, int]:
    return {require_non_bool_int(p, "exponent"): power_family_defect(p) for p in exponents}


def row_nonzero_count(row: tuple[Fraction, ...] | list[Fraction]) -> int:
    return sum(1 for entry in row if require_rational(entry, "entry") != 0)


def at_most_one_nonzero_per_row(rows: tuple[tuple[Fraction, ...], ...] | list[list[Fraction]]) -> bool:
    return all(row_nonzero_count(tuple(row)) <= 1 for row in rows)


def rational_chsh_bounds() -> dict[str, Fraction | bool]:
    """``2 < 14/5`` and ``(14/5)² < 8``, compared without a square root."""
    value = Fraction(14, 5)
    square = value * value
    return {
        "value": value,
        "square": square,
        "above_two": value > 2,
        "square_below_eight": square < 8,
    }


def sample_pair() -> tuple[Mat, Mat]:
    """Concrete rational matrices for the product-rule check."""
    left = (
        (Fraction(1), Fraction(2)),
        (Fraction(0), Fraction(3)),
    )
    right = (
        (Fraction(0), Fraction(1)),
        (Fraction(4), Fraction(1)),
    )
    return left, right


def apply_rotation(
    rotation: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
    vector: tuple[Fraction, Fraction],
) -> tuple[Fraction, Fraction]:
    """Apply a 2 by 2 rational matrix to a rational pair."""
    a, b = vector
    return (
        rotation[0][0] * a + rotation[0][1] * b,
        rotation[1][0] * a + rotation[1][1] * b,
    )


def populations(vector: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    """Replace amplitudes by their squares: the phase-blind population report."""
    return (vector[0] * vector[0], vector[1] * vector[1])


def first_component_parts(
    rotation: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
    vector: tuple[Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    """Split the first output population into diagonal mass plus the cross term.

    The first row is ``(r00, r01)``. For amplitudes ``(a, b)`` the identity is
    ``(r00 a + r01 b)^2 = r00^2 a^2 + r01^2 b^2 + 2 r00 r01 a b``.
    The cross term uses ``r01 = rotation[0][1]``, not the other row.
    """
    r00 = rotation[0][0]
    r01 = rotation[0][1]
    amplitude, partner = vector
    diagonal = r00 * r00 * amplitude * amplitude + r01 * r01 * partner * partner
    cross = Fraction(2) * r00 * r01 * amplitude * partner
    return diagonal, cross, diagonal + cross


def rotation_population_witness() -> dict[str, object]:
    """Paper-110 fiber-descent instance: shared report, split rotated populations.

    The states ``psi± = (3, ±4)/5`` share the population report ``(9/25, 16/25)``.
    The rotation ``R`` has rows ``(3/5, -4/5)`` and ``(4/5, 3/5)``. It sends
    ``psi+`` to ``(-7/25, 24/25)`` with populations ``(49/625, 576/625)`` and
    ``psi-`` to ``(1, 0)``. A section that stores only the plus state predicts
    the first of those populations and misses the second. The population report
    has lost the relative sign that the next measurement uses.
    """
    rotation = (
        (Fraction(3, 5), Fraction(-4, 5)),
        (Fraction(4, 5), Fraction(3, 5)),
    )
    psi_plus = (Fraction(3, 5), Fraction(4, 5))
    psi_minus = (Fraction(3, 5), Fraction(-4, 5))
    populations_input_plus = populations(psi_plus)
    populations_input_minus = populations(psi_minus)
    rotated_plus = apply_rotation(rotation, psi_plus)
    rotated_minus = apply_rotation(rotation, psi_minus)
    populations_plus = populations(rotated_plus)
    populations_minus = populations(rotated_minus)
    diagonal_plus, interference_plus, plus_decomposition = first_component_parts(rotation, psi_plus)
    diagonal_minus, interference_minus, minus_decomposition = first_component_parts(rotation, psi_minus)
    return {
        "shared_report": populations_input_plus,
        "populations_input_minus": populations_input_minus,
        "input_populations_agree": populations_input_plus == populations_input_minus,
        "rotated_plus": rotated_plus,
        "rotated_minus": rotated_minus,
        "populations_plus": populations_plus,
        "populations_minus": populations_minus,
        "diagonal_plus": diagonal_plus,
        "diagonal_minus": diagonal_minus,
        "interference_plus": interference_plus,
        "interference_minus": interference_minus,
        "plus_decomposition": plus_decomposition,
        "minus_decomposition": minus_decomposition,
        "section_prediction": populations_plus,
        "section_misses_other": populations_plus != populations_minus,
    }


def evaluate_wdp_crosswalk() -> dict[str, object]:
    """Run the generator witnesses. ``ok`` is false when a checked relation fails."""
    generator = quarter_turn()
    left, right = sample_pair()
    defects = exponent_selects_two()
    bounds = rational_chsh_bounds()
    classical = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
    mixing = (
        (Fraction(3, 5), Fraction(-4, 5)),
        (Fraction(4, 5), Fraction(3, 5)),
    )
    rotation = rotation_population_witness()
    failures: list[str] = []
    if not leibniz_holds(generator, left, right):
        failures.append("leibniz")
    squared = mat_mul(generator, generator)
    if squared != ((Fraction(-1), Fraction(0)), (Fraction(0), Fraction(-1))):
        failures.append("quarter turn")
    if defects.get(2) != 0 or any(defects[p] == 0 for p in defects if p != 2):
        failures.append("exponent")
    if not bounds["above_two"] or not bounds["square_below_eight"]:
        failures.append("bell")
    if not at_most_one_nonzero_per_row(classical) or at_most_one_nonzero_per_row(mixing):
        failures.append("sparsity")
    if rotation["shared_report"] != (Fraction(9, 25), Fraction(16, 25)):
        failures.append("shared report")
    if rotation["populations_input_minus"] != rotation["shared_report"] or not rotation["input_populations_agree"]:
        failures.append("shared populations")
    if rotation["rotated_plus"] != (Fraction(-7, 25), Fraction(24, 25)):
        failures.append("rotated plus")
    if rotation["rotated_minus"] != (Fraction(1), Fraction(0)):
        failures.append("rotated minus")
    if rotation["populations_minus"] != (Fraction(1), Fraction(0)):
        failures.append("deterministic branch")
    if rotation["populations_plus"] != (Fraction(49, 625), Fraction(576, 625)):
        failures.append("mixed branch")
    if rotation["interference_plus"] != Fraction(-288, 625):
        failures.append("plus interference")
    if rotation["interference_minus"] != Fraction(288, 625):
        failures.append("minus interference")
    if rotation["plus_decomposition"] != Fraction(49, 625):
        failures.append("plus decomposition")
    if rotation["minus_decomposition"] != Fraction(1):
        failures.append("minus decomposition")
    if rotation["section_prediction"] != rotation["populations_plus"] or not rotation["section_misses_other"]:
        failures.append("section map")
    return {
        "receipt": "wdp_generator_crosswalk",
        "AuthorityEffect": "None",
        "ok": not failures,
        "failures": failures,
        "leibniz": leibniz_holds(generator, left, right),
        "defects": defects,
        "bounds": bounds,
        "rotation": rotation,
    }


def main() -> int:
    report = evaluate_wdp_crosswalk()
    defects = report["defects"]
    print(
        "receipt=wdp_generator_crosswalk"
        f" ok={report['ok']}"
        f" defects={defects[1]},{defects[2]},{defects[3]},{defects[4]}"
        " AuthorityEffect=None"
    )
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
