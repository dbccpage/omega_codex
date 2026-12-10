"""Relations recomputed from the shipped exact model, not from a stored receipt."""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

CODE_DIR = Path(__file__).resolve().parents[1]
if str(CODE_DIR) not in sys.path:
    sys.path.insert(0, str(CODE_DIR))

import exact_models

RING = [(0, 1), (1, 2), (2, 3), (0, 3)]
STAR = [(0, 1), (0, 2), (0, 3)]
TRIANGLE = [(0, 1), (1, 2), (0, 2)]
BOND = [(0, 1)]


def test_finite_sign_relations():
    """Criterion 3: meron trace, protected weights, negative fields, tree gauge."""
    meron = exact_models.meron_summary(exact_models.meron_database())
    trace = exact_models.meron_transfer_trace(4, 2, "3")
    assert Fraction(meron["signed_partition"]) == Fraction(trace)
    assert meron["configurations"] > 0
    assert meron["negative_configurations"] > 0

    half = exact_models.auxiliary_summary(exact_models.auxiliary_hubbard(4, RING))
    attractive = exact_models.auxiliary_summary(
        exact_models.auxiliary_hubbard(3, TRIANGLE, fugacity="3/2", attractive=True)
    )
    assert half["negative_fields"] == 0
    assert Fraction(half["determinant_sum"]) >= 0
    assert attractive["negative_fields"] == 0
    assert Fraction(attractive["determinant_sum"]) >= 0

    doped = exact_models.auxiliary_summary(
        exact_models.auxiliary_hubbard(4, RING, 4, "2", "8", "2", field_masks=[15721])
    )
    triangle = exact_models.auxiliary_summary(
        exact_models.auxiliary_hubbard(3, TRIANGLE, 4, "2", "8", "1", field_masks=[1281])
    )
    assert Fraction(doped["first_negative"]["weight"]) < 0
    assert Fraction(triangle["first_negative"]["weight"]) < 0

    star = exact_models.gauge_obstruction(exact_models.occupation_hubbard(4, STAR, 2, 1))
    one_each = exact_models.gauge_obstruction(exact_models.occupation_hubbard(4, STAR, 1, 1))
    protected = exact_models.gauge_obstruction(exact_models.occupation_hubbard(2, BOND, 1, 1))
    assert star["diagonal_sign_gauge"] is False
    assert one_each["diagonal_sign_gauge"] is True
    assert protected["diagonal_sign_gauge"] is True
