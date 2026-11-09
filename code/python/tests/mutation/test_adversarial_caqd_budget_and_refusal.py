"""Mutation / adversarial tests asserting fail-closed refusal of corrupted CAQD inputs."""

from fractions import Fraction
import pytest

from po.caqd import trapezoidal_defect_bound


def test_adversarial_caqd_mutations() -> None:
    # 1. Negative operator norm
    with pytest.raises(ValueError, match="cannot be negative"):
        trapezoidal_defect_bound([[1], [1]], [Fraction(0), Fraction(1)], op_norm=-1)

    # 2. Non-monotone time sequence
    with pytest.raises(ValueError, match="Non-monotone"):
        trapezoidal_defect_bound([[1], [1]], [Fraction(1), Fraction(0)], op_norm=1)

    # 3. Dimension mismatch between times and rates
    with pytest.raises(ValueError, match="length must match"):
        trapezoidal_defect_bound([[1]], [Fraction(0), Fraction(1)], op_norm=1)
