# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

"""l1 harmonic projection and cohomology-class typing over GF(2).

For a residual ``r`` with ``d1 r = 0``, the class ``[r]`` in
``H^1 = ker d1 / im d0`` is the logical parity error. Two questions matter:

**How big is it?**  ``Phi_1([r]) = min over alpha of weight(r + d0 alpha)`` --
the minimum-Hamming-weight representative of the coset ``r + im d0``. This is
the number of parity channels that must be wrong to realize the logical error,
so the minimum over nonzero classes is the array's **code distance**.

**Which one is it?**  The coordinates of ``[r]`` in a fixed basis of ``H^1``.

Non-claim: over GF(2) with 0/1 entries, ``||v||_p^p = weight(v)`` for every
``p``, so l1 and l2 minimisation coincide *identically*, at every Betti number.
No l1-vs-l2 separation is claimed here and none is possible in this carrier.
What ``dim H^1 >= 2`` buys is typing: several distinct nonzero classes, so the
label carries information and per-class minimum weights can differ.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from omega_engine_majorana.core.gf2_matrix import GF2Matrix

#: Default cap on coset elements examined by the l1 search.
DEFAULT_BUDGET: int = 1 << 22


@dataclass(frozen=True)
class L1HarmonicProjection:
    """Result of minimising Hamming weight over the coset ``r + im d0``.

    ``exact`` is the only field that licenses calling ``weight`` a minimum.
    When it is ``False`` the search was capped and ``weight`` is an upper bound.
    """

    weight: int
    representative: list[int]
    alpha: list[int]
    exact: bool
    searched: int
    coset_size: int
    authority_effect: str = "None"

    def as_dict(self) -> dict[str, object]:
        return {
            "phi1_weight": self.weight,
            "phi1_exact": self.exact,
            "phi1_representative": list(self.representative),
            "phi1_alpha": list(self.alpha),
            "phi1_searched": self.searched,
            "phi1_coset_size": self.coset_size,
            "authority_effect": self.authority_effect,
        }


@dataclass(frozen=True)
class H1Basis:
    """A basis of ``H^1`` together with the machinery to place a residual in it."""

    dim: int
    generators: list[list[int]]
    num_channels: int
    _pivots: dict[int, tuple[int, int]] = field(repr=False, default_factory=dict)


# --- bitmask helpers ----------------------------------------------------------


def _vector_to_mask(vector: list[int]) -> int:
    mask = 0
    for index, value in enumerate(vector):
        if value % 2:
            mask |= 1 << index
    return mask


def _mask_to_vector(mask: int, length: int) -> list[int]:
    return [(mask >> index) & 1 for index in range(length)]


def _reduce(pivots: dict[int, tuple[int, int]], mask: int) -> tuple[int, int]:
    """Reduce ``mask`` against the pivot table, accumulating tags.

    Each stored pivot's leading bit is unique, so a nonzero combination of
    pivots always retains the largest such leading bit. If the current leading
    bit has no pivot, ``mask`` is outside the span and reduction stops.
    """
    tag = 0
    while mask:
        high = mask.bit_length() - 1
        entry = pivots.get(high)
        if entry is None:
            break
        pivot_mask, pivot_tag = entry
        mask ^= pivot_mask
        tag ^= pivot_tag
    return mask, tag


def _insert(pivots: dict[int, tuple[int, int]], mask: int, tag: int) -> bool:
    """Insert ``mask`` into the span. Returns ``True`` if it was independent."""
    residue, accumulated = _reduce(pivots, mask)
    if residue == 0:
        return False
    pivots[residue.bit_length() - 1] = (residue, tag ^ accumulated)
    return True


def image_basis(d0_rows: list[list[int]]) -> list[tuple[int, int]]:
    """A basis of ``im d0`` as ``(channel_mask, alpha_mask)`` pairs.

    ``alpha_mask`` records which unit 0-cochains produced the channel mask, so a
    minimising combination can be turned back into a witness ``alpha``.
    """
    if not d0_rows:
        return []
    num_channels = len(d0_rows)
    num_mzm = len(d0_rows[0])

    pivots: dict[int, tuple[int, int]] = {}
    basis: list[tuple[int, int]] = []
    for column in range(num_mzm):
        mask = 0
        for row_index in range(num_channels):
            if d0_rows[row_index][column] % 2:
                mask |= 1 << row_index
        alpha_mask = 1 << column
        residue, accumulated = _reduce(pivots, mask)
        if residue == 0:
            continue
        combined_alpha = alpha_mask ^ accumulated
        pivots[residue.bit_length() - 1] = (residue, combined_alpha)
        basis.append((residue, combined_alpha))
    return basis


# --- l1 harmonic projection ---------------------------------------------------


def l1_harmonic_projection(
    d0_rows: list[list[int]],
    residual: list[int],
    budget: int = DEFAULT_BUDGET,
) -> L1HarmonicProjection:
    """Minimum-Hamming-weight representative of ``residual + im d0``.

    Enumerates the coset by reflected Gray code over a basis of ``im d0``: one
    XOR and one popcount per element. Ties are broken by smallest bitmask, so
    the representative is canonical and replay-stable.

    ``budget`` caps the number of elements examined. When the coset is larger
    than the budget the result is an **upper bound** and ``exact`` is ``False``.
    """
    if budget < 1:
        raise ValueError("budget must be >= 1")

    num_channels = len(d0_rows)
    num_mzm = len(d0_rows[0]) if d0_rows else 0
    if len(residual) != num_channels:
        raise ValueError(
            f"residual length ({len(residual)}) must equal the channel count "
            f"({num_channels})"
        )

    basis = image_basis(d0_rows)
    rank = len(basis)
    coset_size = 1 << rank

    start = _vector_to_mask(residual)
    best_mask = start
    best_weight = start.bit_count()
    best_alpha = 0

    current = start
    alpha_bits = 0
    limit = min(coset_size, budget)
    for step in range(1, limit):
        position = (step & -step).bit_length() - 1
        channel_mask, alpha_mask = basis[position]
        current ^= channel_mask
        alpha_bits ^= alpha_mask
        weight = current.bit_count()
        if weight < best_weight or (weight == best_weight and current < best_mask):
            best_weight = weight
            best_mask = current
            best_alpha = alpha_bits

    return L1HarmonicProjection(
        weight=best_weight,
        representative=_mask_to_vector(best_mask, num_channels),
        alpha=_mask_to_vector(best_alpha, num_mzm),
        exact=coset_size <= budget,
        searched=limit,
        coset_size=coset_size,
    )


# --- cohomology basis and class typing ----------------------------------------


def h1_basis(d0_rows: list[list[int]], d1_rows: list[list[int]]) -> H1Basis:
    """A basis of ``H^1 = ker d1 / im d0``.

    ``im d0`` is loaded first with a zero tag; each kernel vector that is still
    independent becomes a generator, tagged by its index. The pivot table then
    carries, for every stored vector, which generators it is congruent to
    modulo ``im d0`` -- which is exactly what class typing needs.
    """
    num_channels = len(d0_rows)
    pivots: dict[int, tuple[int, int]] = {}
    for channel_mask, _alpha_mask in image_basis(d0_rows):
        _insert(pivots, channel_mask, 0)

    d1 = GF2Matrix(d1_rows, cols=num_channels)
    kernel = d1.kernel_basis() if d1.rows else _identity_rows(num_channels)

    generators: list[list[int]] = []
    for vector in kernel:
        mask = _vector_to_mask(vector)
        if _insert(pivots, mask, 1 << len(generators)):
            generators.append(list(vector))

    return H1Basis(
        dim=len(generators),
        generators=generators,
        num_channels=num_channels,
        _pivots=pivots,
    )


def _identity_rows(size: int) -> list[list[int]]:
    return [[1 if i == j else 0 for j in range(size)] for i in range(size)]


def class_coordinates(basis: H1Basis, residual: list[int]) -> list[int] | None:
    """Coordinates of ``[residual]`` in ``basis``, or ``None`` if not closed.

    ``None`` means the residual lies outside ``ker d1``, so it is not in any
    cohomology class -- an `OpenObstruction`, not a logical error.
    """
    if len(residual) != basis.num_channels:
        raise ValueError(
            f"residual length ({len(residual)}) must equal the channel count "
            f"({basis.num_channels})"
        )
    remainder, tag = _reduce(basis._pivots, _vector_to_mask(residual))
    if remainder:
        return None
    return [(tag >> index) & 1 for index in range(basis.dim)]


def class_representative(basis: H1Basis, coordinates: list[int]) -> list[int]:
    """Build a representative of the class with the given coordinates."""
    if len(coordinates) != basis.dim:
        raise ValueError(
            f"coordinates length ({len(coordinates)}) must equal dim H^1 "
            f"({basis.dim})"
        )
    vector = [0] * basis.num_channels
    for index, bit in enumerate(coordinates):
        if bit % 2:
            vector = [a ^ b for a, b in zip(vector, basis.generators[index])]
    return vector


def code_distance(
    d0_rows: list[list[int]],
    d1_rows: list[list[int]],
    budget: int = DEFAULT_BUDGET,
) -> tuple[int | None, bool]:
    """Minimum ``Phi_1`` over the nonzero classes of ``H^1``.

    Returns ``(None, True)`` when ``H^1 = 0``: there is no nontrivial class, so
    there is no logical error to weigh. The boolean is ``True`` only if every
    class was searched exactly.
    """
    basis = h1_basis(d0_rows, d1_rows)
    if basis.dim == 0:
        return None, True

    best: int | None = None
    all_exact = True
    for code in range(1, 1 << basis.dim):
        coordinates = [(code >> index) & 1 for index in range(basis.dim)]
        representative = class_representative(basis, coordinates)
        projection = l1_harmonic_projection(d0_rows, representative, budget=budget)
        all_exact = all_exact and projection.exact
        best = projection.weight if best is None else min(best, projection.weight)
    return best, all_exact
