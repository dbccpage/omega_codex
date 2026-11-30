"""Edge-derived ordered dual-cell word and its algebraic control.

Two triangles with squared lengths 1, 1, and 4/5 supply cosine 3/5 and sine 4/5.
The word that uses both cosine-law rotations is not the identity. The identity
control places the second rotation at the conjugate inverse of the first.
That placement is not a dihedral holonomy of one shared 4-complex.
AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

from gr_l1.domain.regge.freudenthal_bianchi import ordered_dual_cell_bianchi_word
from gr_l1.domain.result import DomainError, Err, Ok, Result

Matrix = list[list[Fraction]]


def _mul(left: Matrix, right: Matrix) -> Matrix:
    return [
        [sum((left[i][k] * right[k][j] for k in range(3)), Fraction(0)) for j in range(3)]
        for i in range(3)
    ]


def _transpose(matrix: Matrix) -> Matrix:
    return [list(col) for col in zip(*matrix, strict=True)]


def _plane_rotation(cosine: Fraction, sine: Fraction, plane: tuple[int, int]) -> Matrix:
    matrix = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]
    a, b = plane
    matrix[a][a] = cosine
    matrix[a][b] = -sine
    matrix[b][a] = sine
    matrix[b][b] = cosine
    return matrix


def _cosine_from_squares(opposite: Fraction, left: Fraction, right: Fraction) -> Fraction:
    """Return the cosine when the two adjacent squared lengths are 1."""
    return (left + right - opposite) / 2


def _require_word(
    transports: list[Matrix], rotations: list[Matrix], signs: list[int]
) -> Result[dict[str, object], DomainError]:
    word = ordered_dual_cell_bianchi_word(transports, rotations, signs)
    if isinstance(word, Err):
        return word
    return Ok(word.value)


def edge_derived_dual_cell_word() -> Result[dict[str, object], DomainError]:
    """Derive one SO(3) word from squared lengths and record the closure gap."""
    hinge_squares = {
        "edge_01": Fraction(1),
        "edge_02": Fraction(1),
        "edge_12": Fraction(4, 5),
    }
    transport_squares = {
        "edge_03": Fraction(1),
        "edge_04": Fraction(1),
        "edge_34": Fraction(4, 5),
    }
    hinge_cosine = _cosine_from_squares(
        hinge_squares["edge_12"], hinge_squares["edge_01"], hinge_squares["edge_02"]
    )
    transport_cosine = _cosine_from_squares(
        transport_squares["edge_34"], transport_squares["edge_03"], transport_squares["edge_04"]
    )
    if hinge_cosine != Fraction(3, 5) or transport_cosine != Fraction(3, 5):
        return Err(
            DomainError("COSINE_NOT_DERIVED", "The 3-4-5 face cosine did not come out 3/5"),
            refusal=True,
        )
    sine = Fraction(4, 5)
    if hinge_cosine**2 + sine**2 != 1:
        return Err(
            DomainError("SINE_COMPLEMENT", "The sine is not the rational complement"),
            refusal=True,
        )
    identity = _plane_rotation(Fraction(1), Fraction(0), (0, 1))
    rotation = _plane_rotation(hinge_cosine, sine, (0, 1))
    transport = _plane_rotation(transport_cosine, sine, (1, 2))
    placed = _mul(_transpose(transport), _mul(_transpose(rotation), transport))
    derived = _require_word([identity, transport], [rotation, rotation], [1, 1])
    if isinstance(derived, Err):
        return derived
    algebraic = _require_word([identity, transport], [rotation, placed], [1, 1])
    if isinstance(algebraic, Err):
        return algebraic
    omitted = _require_word([identity, identity], [rotation, placed], [1, 1])
    if isinstance(omitted, Err):
        return omitted
    reversed_factor = _require_word([identity, transport], [rotation, placed], [1, -1])
    if isinstance(reversed_factor, Err):
        return reversed_factor
    lorentz = _lorentz_refusal()
    if isinstance(lorentz, Err) and lorentz.error.code != "NON_ORTHOGONAL_FACTOR":
        return lorentz
    if not isinstance(lorentz, Err):
        return Err(
            DomainError("LORENTZ_FACTOR_ADMITTED", "A Lorentz boost was accepted as orthogonal"),
            refusal=True,
        )
    return Ok(
        {
            "authority_effect": "None",
            "geometric_bianchi": "unresolved",
            "comparison_class": (
                "Edge-derived orthogonal dual 3-cell words on one closed curved complex"
            ),
            "closure_gap": (
                "The identity control sets the second rotation to T^{-1} U^{-1} T. "
                "The word whose two hinge rotations are both cosine-law matrices "
                "from the supplied squares is not the identity."
            ),
            "base_point": 0,
            "orientations": [1, 1],
            "paths_to_base": ["hinge plane is the base frame", "triangle 0-3-4"],
            "multiplication_order": "T U T^{-1} from hinge 1 then hinge 2",
            "hinge_squares": {key: str(value) for key, value in hinge_squares.items()},
            "transport_squares": {key: str(value) for key, value in transport_squares.items()},
            "algebraic_control_is_identity": algebraic.value["is_identity"],
            "algebraic_control_product": algebraic.value["product"],
            "edge_derived_word_is_identity": derived.value["is_identity"],
            "edge_derived_product": derived.value["product"],
            "omitted_transport_is_identity": omitted.value["is_identity"],
            "reversed_factor_is_identity": reversed_factor.value["is_identity"],
            "lorentz_boost_refusal": lorentz.error.code,
            "s4b_term_mismatch": (
                "The S4b detector transport is a normal-plane rotation. "
                "This orthogonal word does not use that Lorentzian family. "
                "A rational Lorentz boost is refused instead of being coerced."
            ),
        }
    )


def _lorentz_refusal() -> Result[dict[str, object], DomainError]:
    boost = [
        [Fraction(5, 4), Fraction(3, 4)],
        [Fraction(3, 4), Fraction(5, 4)],
    ]
    return ordered_dual_cell_bianchi_word([boost], [boost], [1])
