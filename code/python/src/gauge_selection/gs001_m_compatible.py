"""GS-001: M-compatible gauge classification for Banach presheaves.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Iterable, Sequence, Set, Tuple

from po.core import require_matrix, require_vector


def is_m_compatible(
    symmetry_generators: Iterable[Sequence[Sequence[object]]],
    gauge_weights: Sequence[object],
) -> bool:
    """Check if a weight profile is invariant under declared bounded linear symmetries M."""
    qw = require_vector(gauge_weights, "gauge_weights")
    dim = len(qw)
    if dim < 1:
        raise ValueError("gauge_weights cannot be empty")
    if any(w <= 0 for w in qw):
        raise ValueError("gauge_weights must be strictly positive")

    for g_idx, gen in enumerate(symmetry_generators):
        qgen = require_matrix(gen, f"symmetry_generators[{g_idx}]")
        if len(qgen) != dim or any(len(row) != dim for row in qgen):
            raise ValueError(
                f"Symmetry generator dimension ({len(qgen)}x{len(qgen[0]) if qgen else 0}) "
                f"does not match gauge weight dimension ({dim}x{dim})"
            )
        for i in range(dim):
            col = [qgen[r][i] for r in range(dim)]
            norm_col = sum(qw[r] * abs(col[r]) for r in range(dim))
            if norm_col != qw[i]:
                return False
    return True


def order_reversal_check(
    m1_generators: Iterable[Sequence[Sequence[object]]],
    m2_generators: Iterable[Sequence[Sequence[object]]],
    candidates: Iterable[Sequence[object]],
) -> bool:
    """Verify order reversal: M1 ⊆ M2 implies CompatibleGauges(M2) ⊆ CompatibleGauges(M1)."""
    m1_set: set[tuple[tuple[Fraction, ...], ...]] = {
        require_matrix(g, f"m1_generators[{i}]") for i, g in enumerate(m1_generators)
    }
    m2_set: set[tuple[tuple[Fraction, ...], ...]] = {
        require_matrix(g, f"m2_generators[{i}]") for i, g in enumerate(m2_generators)
    }
    if not m1_set.issubset(m2_set):
        raise ValueError("m1 must be a subset of m2 to test order reversal")

    qcandidates: set[tuple[Fraction, ...]] = {
        require_vector(c, f"candidates[{i}]") for i, c in enumerate(candidates)
    }

    g1 = {w for w in qcandidates if is_m_compatible(m1_set, w)}
    g2 = {w for w in qcandidates if is_m_compatible(m2_set, w)}
    return g2.issubset(g1)
