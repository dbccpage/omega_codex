"""Component repair weak duality and operator norm column bounds.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def verify_projection_floor(col_norms: Sequence[object]) -> Outcome[Fraction]:
    c_list = [require_fraction(c, "col_norm") for c in col_norms]
    max_norm = max(c_list)
    # 4/3 projection floor: max col norm >= 4/3
    if max_norm < Fraction(4, 3):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Operator norm column bound violated: {max_norm} < 4/3")
    return Accepted(max_norm)
