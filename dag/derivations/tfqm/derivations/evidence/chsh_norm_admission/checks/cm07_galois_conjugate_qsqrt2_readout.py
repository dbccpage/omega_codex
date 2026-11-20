"""Countermodel 07: Galois-Conjugate Q(sqrt(2)) Readout Rule g_sigma(c) = sigma(c)^2.

Demonstrates in exact Q(sqrt(2)) arithmetic (self-contained Qsqrt2 below)
that the 2-sector Hadamard weight-conservation condition
    g((a + b) / sqrt(2)) + g((a - b) / sqrt(2)) = g(a) + g(b),
together with non-negativity g(c) >= 0 and normalization g(c_1) + g(c_2) = 1 on states
satisfying c_1^2 + c_2^2 = 1 over Q(sqrt(2)), does NOT by itself uniquely select the
standard Born rule g_Born(c) = iota(c)^2 unless a fixed real embedding
iota : Q(sqrt(2)) -> R and a power-law form |iota(c)|^k in that fixed embedding are
explicitly declared.

Mathematical Mechanism:
1. The quadratic field Q(sqrt(2)) = {x + y*sqrt(2) : x, y in Q} has a non-trivial
   Galois automorphism sigma : Q(sqrt(2)) -> Q(sqrt(2)) given by
       sigma(x + y*sqrt(2)) = x - y*sqrt(2).
2. Composing the standard real embedding iota with sigma yields a second real embedding
   iota_sigma = iota o sigma with iota_sigma(sqrt(2)) = -sqrt(2), and induces the
   Galois-conjugate quadratic readout rule:
       g_sigma(c) := sigma(c)^2  (evaluated in R via the positive real ordering of Qsqrt2).
3. Because sigma(sqrt(2)) = -sqrt(2) and (-sqrt(2))^2 = 2, for all a, b in Q(sqrt(2)):
       g_sigma((a + b) / sqrt(2)) + g_sigma((a - b) / sqrt(2))
       = ((sigma(a) + sigma(b)) / (-sqrt(2)))^2 + ((sigma(a) - sigma(b)) / (-sqrt(2)))^2
       = (sigma(a) + sigma(b))^2 / 2 + (sigma(a) - sigma(b))^2 / 2
       = sigma(a)^2 + sigma(b)^2
       = g_sigma(a) + g_sigma(b).
4. For every normalized state c = (c_1, c_2) in Q(sqrt(2))^2 with c_1^2 + c_2^2 = 1:
   - g_sigma(c_i) = sigma(c_i)^2 >= 0 in the positive real ordering, and
   - g_sigma(c_1) + g_sigma(c_2) = sigma(c_1^2 + c_2^2) = sigma(1) = 1.
5. Explicit State Divergence Witness:
   On the normalized state
       c = ( -(3 + 8*sqrt(2)) / 17,  (12 - 2*sqrt(2)) / 17 ),
   - Standard Born rule g_Born(c) = c^2 gives:
       g_Born(c_1) = (137 + 48*sqrt(2)) / 289  approx 0.708935 (0.709),
       g_Born(c_2) = (152 - 48*sqrt(2)) / 289  approx 0.291065 (0.291).
   - Galois-conjugate rule g_sigma(c) = sigma(c)^2 gives:
       g_sigma(c_1) = (137 - 48*sqrt(2)) / 289 approx 0.239162 (0.239),
       g_sigma(c_2) = (152 + 48*sqrt(2)) / 289 approx 0.760838 (0.761).
   Thus Hadamard weight conservation selects the exponent k = 2 only AFTER fixing a
   real embedding iota : Q(sqrt(2)) -> R and restricting to power laws |iota(c)|^k.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import total_ordering
import math
from typing import NamedTuple

# Exact Q(sqrt(2)) arithmetic, kept here so this check runs on its own.


def rational(value: int | Fraction) -> Fraction:
    if type(value) not in (int, Fraction):
        raise TypeError("an exact integer or Fraction is required")
    return Fraction(value)


@total_ordering
@dataclass(frozen=True, eq=False)
class Qsqrt2:
    """a + b*sqrt(2), ordered at the positive real embedding, without floats."""

    a: Fraction = Fraction(0)
    b: Fraction = Fraction(0)

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", rational(self.a))
        object.__setattr__(self, "b", rational(self.b))

    def __add__(self, other: object) -> Qsqrt2:
        other = exact(other)
        return Qsqrt2(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self) -> Qsqrt2:
        return Qsqrt2(-self.a, -self.b)

    def __sub__(self, other: object) -> Qsqrt2:
        return self + (-exact(other))

    def __rsub__(self, other: object) -> Qsqrt2:
        return exact(other) - self

    def __mul__(self, other: object) -> Qsqrt2:
        other = exact(other)
        return Qsqrt2(self.a * other.a + 2 * self.b * other.b,
                      self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __truediv__(self, other: object) -> Qsqrt2:
        other = exact(other)
        denominator = other.a * other.a - 2 * other.b * other.b
        if denominator == 0:
            raise ZeroDivisionError("division by zero in Q(sqrt(2))")
        return self * Qsqrt2(other.a / denominator, -other.b / denominator)

    def __rtruediv__(self, other: object) -> Qsqrt2:
        return exact(other) / self

    def sign(self) -> int:
        if self.a == 0:
            return (self.b > 0) - (self.b < 0)
        if self.b == 0:
            return (self.a > 0) - (self.a < 0)
        if self.a > 0 and self.b > 0:
            return 1
        if self.a < 0 and self.b < 0:
            return -1
        difference = self.a * self.a - 2 * self.b * self.b
        # Equality cannot occur for nonzero rational a and b.
        return ((difference > 0) - (difference < 0)) * (1 if self.a > 0 else -1)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Qsqrt2) and type(other) not in (int, Fraction):
            return False
        other = exact(other)
        return self.a == other.a and self.b == other.b

    def __hash__(self) -> int:
        return hash(self.a) if self.b == 0 else hash((self.a, self.b))

    def __lt__(self, other: object) -> bool:
        return (self - other).sign() < 0

    def __abs__(self) -> Qsqrt2:
        return -self if self.sign() < 0 else self

    def serialized(self) -> dict[str, str]:
        return {"rational": str(self.a), "sqrt2_coefficient": str(self.b)}


def exact(value: object) -> Qsqrt2:
    return value if isinstance(value, Qsqrt2) else Qsqrt2(rational(value))


ROOT_TWO = Qsqrt2(0, 1)


class GaloisConjugateWitness(NamedTuple):
    state: tuple[Qsqrt2, Qsqrt2]
    born_weights: tuple[Qsqrt2, Qsqrt2]
    conjugate_weights: tuple[Qsqrt2, Qsqrt2]
    hadamard_state: tuple[Qsqrt2, Qsqrt2]
    hadamard_born_weights: tuple[Qsqrt2, Qsqrt2]
    hadamard_conjugate_weights: tuple[Qsqrt2, Qsqrt2]


def galois_conjugate(value: object) -> Qsqrt2:
    """Apply the non-trivial Galois automorphism sigma(a + b*sqrt(2)) = a - b*sqrt(2)."""
    val = exact(value)
    return Qsqrt2(val.a, -val.b)


def born_readout(value: object) -> Qsqrt2:
    """Standard Born quadratic readout g_Born(c) = c^2 in the positive real embedding."""
    val = exact(value)
    return val * val


def galois_conjugate_readout(value: object) -> Qsqrt2:
    """Galois-conjugate quadratic readout g_sigma(c) = sigma(c)^2."""
    conj = galois_conjugate(value)
    return conj * conj


def convex_combination_readout(value: object, lam: Fraction = Fraction(1, 2)) -> Qsqrt2:
    """Convex combination readout g_lambda(c) = lambda * g_Born(c) + (1 - lambda) * g_sigma(c)."""
    if type(lam) is not Fraction:
        lam = Fraction(lam)
    return lam * born_readout(value) + (Fraction(1) - lam) * galois_conjugate_readout(value)


def hadamard_two_sector(a: object, b: object) -> tuple[Qsqrt2, Qsqrt2]:
    """Exact 2-sector Hadamard transform ((a + b)/sqrt(2), (a - b)/sqrt(2)) over Q(sqrt(2))."""
    a_val = exact(a)
    b_val = exact(b)
    return ((a_val + b_val) / ROOT_TWO, (a_val - b_val) / ROOT_TWO)


def to_float_approx(value: Qsqrt2) -> float:
    """Convert Qsqrt2 to float solely for human-readable diagnostic display."""
    return float(value.a) + float(value.b) * math.sqrt(2.0)


def build_galois_conjugate_witness() -> GaloisConjugateWitness:
    """Construct the exact Q(sqrt(2)) state witness separating g_Born from g_sigma."""
    c1 = -(Qsqrt2(3, 8)) / 17
    c2 = Qsqrt2(12, -2) / 17
    state = (c1, c2)

    born_w = (born_readout(c1), born_readout(c2))
    conj_w = (galois_conjugate_readout(c1), galois_conjugate_readout(c2))

    h_plus, h_minus = hadamard_two_sector(c1, c2)
    hadamard_state = (h_plus, h_minus)
    hadamard_born_w = (born_readout(h_plus), born_readout(h_minus))
    hadamard_conj_w = (
        galois_conjugate_readout(h_plus),
        galois_conjugate_readout(h_minus),
    )

    return GaloisConjugateWitness(
        state=state,
        born_weights=born_w,
        conjugate_weights=conj_w,
        hadamard_state=hadamard_state,
        hadamard_born_weights=hadamard_born_w,
        hadamard_conjugate_weights=hadamard_conj_w,
    )


def test_galois_conjugate_qsqrt2_readout() -> None:
    """Verify field automorphism properties, 625-pair Hadamard conservation, and state divergence."""
    # 1. Verify sigma is an order-2 field automorphism of Q(sqrt(2)) fixing Q and negating sqrt(2)
    assert galois_conjugate(1) == Qsqrt2(1, 0)
    assert galois_conjugate(ROOT_TWO) == -ROOT_TWO

    # Construct the 5x5 = 25-element grid in Q(sqrt(2)) (yielding 25 * 25 = 625 pairs in Q(sqrt(2))^2)
    coeff_grid = (Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1))
    grid_samples = [Qsqrt2(ca, cb) for ca in coeff_grid for cb in coeff_grid]
    assert len(grid_samples) == 25

    extra_samples = [
        Qsqrt2(Fraction(-3, 17), Fraction(-8, 17)),
        Qsqrt2(Fraction(12, 17), Fraction(-2, 17)),
        Qsqrt2(Fraction(5, 7), Fraction(-3, 11)),
        Qsqrt2(Fraction(-2, 5), Fraction(9, 4)),
    ]
    samples = grid_samples + extra_samples

    for x in samples:
        assert galois_conjugate(galois_conjugate(x)) == x
        assert galois_conjugate_readout(x) >= 0
        assert galois_conjugate_readout(x) == galois_conjugate(born_readout(x))
        for y in extra_samples:
            assert galois_conjugate(x + y) == galois_conjugate(x) + galois_conjugate(y)
            assert galois_conjugate(x - y) == galois_conjugate(x) - galois_conjugate(y)
            assert galois_conjugate(x * y) == galois_conjugate(x) * galois_conjugate(y)
            if y != 0:
                assert galois_conjugate(x / y) == galois_conjugate(x) / galois_conjugate(y)

    # 2. Verify exact 2-sector Hadamard conservation across all 25 * 25 = 625 grid pairs (a, b)
    pair_count = 0
    for a in grid_samples:
        for b in grid_samples:
            pair_count += 1
            h_plus, h_minus = hadamard_two_sector(a, b)
            assert born_readout(h_plus) + born_readout(h_minus) == born_readout(a) + born_readout(b)
            assert (
                galois_conjugate_readout(h_plus) + galois_conjugate_readout(h_minus)
                == galois_conjugate_readout(a) + galois_conjugate_readout(b)
            )
            assert (
                convex_combination_readout(h_plus, Fraction(1, 2))
                + convex_combination_readout(h_minus, Fraction(1, 2))
                == convex_combination_readout(a, Fraction(1, 2))
                + convex_combination_readout(b, Fraction(1, 2))
            )
    assert pair_count == 625

    # 3. Verify the explicit normalized state witness c = (-(3+8*sqrt(2))/17, (12-2*sqrt(2))/17)
    w = build_galois_conjugate_witness()
    c1, c2 = w.state
    assert c1 == Qsqrt2(Fraction(-3, 17), Fraction(-8, 17))
    assert c2 == Qsqrt2(Fraction(12, 17), Fraction(-2, 17))

    # Exact algebraic expressions for the Born and Galois-conjugate weights
    expected_born_1 = Qsqrt2(Fraction(137, 289), Fraction(48, 289))
    expected_born_2 = Qsqrt2(Fraction(152, 289), Fraction(-48, 289))
    expected_conj_1 = Qsqrt2(Fraction(137, 289), Fraction(-48, 289))
    expected_conj_2 = Qsqrt2(Fraction(152, 289), Fraction(48, 289))

    assert w.born_weights == (expected_born_1, expected_born_2)
    assert w.conjugate_weights == (expected_conj_1, expected_conj_2)

    # Non-negativity in the positive real ordering of Qsqrt2
    assert w.born_weights[0] > 0 and w.born_weights[1] > 0
    assert w.conjugate_weights[0] > 0 and w.conjugate_weights[1] > 0

    # Normalization before and after the 2-sector Hadamard transform
    assert w.born_weights[0] + w.born_weights[1] == 1
    assert w.conjugate_weights[0] + w.conjugate_weights[1] == 1
    assert w.hadamard_born_weights[0] + w.hadamard_born_weights[1] == 1
    assert w.hadamard_conjugate_weights[0] + w.hadamard_conjugate_weights[1] == 1

    # Strict divergence between Born and Galois-conjugate readouts on the state
    assert w.born_weights[0] != w.conjugate_weights[0]
    assert w.born_weights[1] != w.conjugate_weights[1]
    assert w.born_weights[0] - w.conjugate_weights[0] == Qsqrt2(0, Fraction(96, 289))

    # Check exact rational enclosures corresponding to 0.709 / 0.291 vs. 0.239 / 0.761
    # Since 48*sqrt(2) = sqrt(4608) and 67.88 < sqrt(4608) < 67.89:
    assert Fraction(708, 1000) < w.born_weights[0] < Fraction(710, 1000)
    assert Fraction(290, 1000) < w.born_weights[1] < Fraction(292, 1000)
    assert Fraction(238, 1000) < w.conjugate_weights[0] < Fraction(240, 1000)
    assert Fraction(760, 1000) < w.conjugate_weights[1] < Fraction(762, 1000)

    # 4. Verify convex-combination Q-quadratic family g_lambda(c) = lambda*c^2 + (1-lambda)*sigma(c)^2
    # conserves Hadamard weights and normalizes on c, while failing field-embedding multiplicativity
    for lam in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
        w1_lam = convex_combination_readout(c1, lam)
        w2_lam = convex_combination_readout(c2, lam)
        assert w1_lam > 0 and w2_lam > 0
        assert w1_lam + w2_lam == 1
        assert w1_lam != w.born_weights[0] and w1_lam != w.conjugate_weights[0]
    assert convex_combination_readout(c1, Fraction(1, 2)) == Qsqrt2(Fraction(137, 289), Fraction(0))
    assert convex_combination_readout(c2, Fraction(1, 2)) == Qsqrt2(Fraction(152, 289), Fraction(0))
    unit_u = Qsqrt2(1, 1)  # 1 + sqrt(2)
    g_u = convex_combination_readout(unit_u, Fraction(1, 2))
    g_u_sq = convex_combination_readout(unit_u * unit_u, Fraction(1, 2))
    assert g_u == 3
    assert g_u_sq == 17
    assert g_u_sq != g_u * g_u


if __name__ == "__main__":
    test_galois_conjugate_qsqrt2_readout()
    w = build_galois_conjugate_witness()
    print("=== Countermodel 07: Galois-Conjugate Q(sqrt(2)) Readout Rule ===")
    print(f"State c_1: {w.state[0].serialized()}")
    print(f"State c_2: {w.state[1].serialized()}")
    print(
        f"Born weights g_Born(c):      "
        f"{to_float_approx(w.born_weights[0]):.6f}, {to_float_approx(w.born_weights[1]):.6f} "
        f"(sum = {w.born_weights[0] + w.born_weights[1]})"
    )
    print(
        f"Conjugate weights g_sigma(c): "
        f"{to_float_approx(w.conjugate_weights[0]):.6f}, {to_float_approx(w.conjugate_weights[1]):.6f} "
        f"(sum = {w.conjugate_weights[0] + w.conjugate_weights[1]})"
    )
    print("STATUS: VERIFIED (Hadamard conservation holds for g_sigma; weights diverge from Born)")
