from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
MUB6_ROOT = REPO_ROOT / "python"
if str(MUB6_ROOT) not in sys.path:
    sys.path.insert(0, str(MUB6_ROOT))

from fractions import Fraction

from mub6_d6_wall_attainment_exact import (  # noqa: E402
    A_VAL, B_VAL, C_VAL, Cyc, L1, N_A, N_B, N_C, SQRT2, SQRT3, SQRT6,
    SQRT_NA_NB, SQRT_NA_NC, SQRT_NB_NC, main,
)


def test_cyclotomic_field_arithmetic() -> None:
    assert SQRT2 * SQRT2 == Cyc.rat(2)
    assert SQRT3 * SQRT3 == Cyc.rat(3)
    assert SQRT6 == SQRT2 * SQRT3
    z = Cyc.zeta(1)
    assert (z * z.inv()) == Cyc.rat(1)
    assert (z * z.conj()) == Cyc.rat(1)  # |zeta| = 1
    five = L1(Cyc(), Cyc.rat(1))         # sqrt5
    assert (five * five) == L1.rat(5)
    assert (five * five.inv()) == L1.rat(1)


def test_profile_symmetric_functions_exact() -> None:
    e1 = A_VAL + B_VAL + C_VAL
    e2 = A_VAL * B_VAL + A_VAL * C_VAL + B_VAL * C_VAL
    e3 = A_VAL * B_VAL * C_VAL
    assert e1 == Cyc.rat(Fraction(1, 2))
    assert e2 == (Cyc.rat(36) + SQRT6) * Cyc.rat(Fraction(1, 480))
    assert e3 == (Cyc.rat(444) + Cyc.rat(59) * SQRT6) * Cyc.rat(Fraction(1, 144000))


def test_witness_moduli_and_denestings_exact() -> None:
    assert (N_A + N_B + N_C) == L1.rat(1)
    assert (SQRT_NA_NB * SQRT_NA_NB - N_A * N_B).is_zero()
    assert (SQRT_NA_NC * SQRT_NA_NC - N_A * N_C).is_zero()
    assert (SQRT_NB_NC * SQRT_NB_NC - N_B * N_C).is_zero()
    prod = SQRT_NA_NB * SQRT_NA_NC * SQRT_NB_NC
    assert (prod - N_A * N_B * N_C).is_zero()


def test_full_exact_attainment_verification() -> None:
    # the whole theorem: 18 overlap identities + democratic counts + W
    assert main() == 0
