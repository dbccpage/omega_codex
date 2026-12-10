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

from collections import deque
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Optional, Sequence

from omega_engine_majorana.core.gf2_matrix import GF2Matrix
from omega_engine_majorana.core.gf2_schema import mod2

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
        if mod2(value):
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
    if any(len(row) != num_mzm for row in d0_rows):
        raise ValueError("D0 must be rectangular")

    pivots: dict[int, tuple[int, int]] = {}
    basis: list[tuple[int, int]] = []
    for column in range(num_mzm):
        mask = 0
        for row_index in range(num_channels):
            if mod2(d0_rows[row_index][column]):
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
    if type(budget) is not int or budget < 1:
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


# --- exact rational LP dual relaxation and certification ----------------------


@dataclass(frozen=True)
class Phi1LpDualReceipt:
    """Exact rational LP lower bound + dual witness for Phi_1([r]) over GF(2).

    AuthorityEffect: None.
    """

    lp_lower_bound: Fraction
    lp_ceiling: int
    coset_upper_bound: int
    coset_search_exact: bool
    lp_certifies_exact: bool
    exact_gap: Fraction
    duality_gap: Fraction
    dual_y: tuple[Fraction, ...]
    dual_edge_weights: tuple[Fraction, ...]
    cut_cycles: tuple[tuple[int, ...], ...]
    primal_omega: tuple[Fraction, ...]
    dual_verified: bool
    authority_effect: str = "None"


def _fraction_ceil(val: Fraction) -> int:
    if val <= 0:
        return 0
    return (val.numerator + val.denominator - 1) // val.denominator


def _require_strict_int_bit(val: object) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"GF(2) entry must be a strict int, got {type(val).__name__}")
    return val & 1


def _gf2_dot(a: Sequence[int], b: Sequence[int]) -> int:
    acc = 0
    for x, y in zip(a, b):
        acc ^= _require_strict_int_bit(x) & _require_strict_int_bit(y)
    return acc & 1


def _shortest_odd_cycle_for_edge(
    edge_idx: int,
    endpoints: list[tuple[int, int]],
    adj: list[list[tuple[int, int]]],
    bits: list[int],
    num_edges: int,
) -> Optional[tuple[int, ...]]:
    u, v = endpoints[edge_idx]
    target_parity = 1 ^ bits[edge_idx]
    num_v = len(adj)
    visited = [[False, False] for _ in range(num_v)]
    parent: list[list[Optional[tuple[int, int, int]]]] = [[None, None] for _ in range(num_v)]
    visited[u][0] = True
    queue: deque[tuple[int, int]] = deque([(u, 0)])
    while queue:
        curr, par = queue.popleft()
        if curr == v and par == target_parity:
            cycle = [0] * num_edges
            cycle[edge_idx] = 1
            node, p = curr, par
            while node != u or p != 0:
                prev_info = parent[node][p]
                if prev_info is None:
                    raise RuntimeError("BFS parent chain missing while reconstructing parity cycle")
                prev_node, prev_p, e_id = prev_info
                cycle[e_id] ^= 1
                node, p = prev_node, prev_p
            return tuple(cycle)
        for nxt, e_id in adj[curr]:
            if e_id == edge_idx:
                continue
            nxt_p = par ^ bits[e_id]
            if not visited[nxt][nxt_p]:
                visited[nxt][nxt_p] = True
                parent[nxt][nxt_p] = (curr, par, e_id)
                queue.append((nxt, nxt_p))
    return None


def extract_odd_parity_cycles(
    d0: GF2Matrix,
    residual: Sequence[int],
    d1: Optional[GF2Matrix] = None,
) -> list[tuple[int, ...]]:
    """Collect GF(2) dual-kernel cycles c in ker(d0^T) with <c, residual> = 1 (mod 2)."""
    bits = [_require_strict_int_bit(x) for x in residual]
    if len(bits) != d0.rows:
        raise ValueError(f"residual length ({len(bits)}) must equal d0 rows ({d0.rows})")

    d0_t = d0.transpose()
    kernel_basis = [list(v) for v in d0_t.kernel_basis()]
    seen: set[tuple[int, ...]] = set()
    cycles: list[tuple[int, ...]] = []

    def _maybe_add(vec: Sequence[int]) -> None:
        t = tuple(_require_strict_int_bit(x) for x in vec)
        if len(t) != d0.rows or sum(t) == 0:
            return
        if _gf2_dot(t, bits) != 1:
            return
        if any(b != 0 for b in d0_t.mat_vec_mul(list(t))):
            return
        if t not in seen:
            seen.add(t)
            cycles.append(t)

    if d1 is not None and d1.cols == d0.rows:
        for row in d1.data:
            _maybe_add(row)

    odd_anchor: Optional[list[int]] = None
    for b in kernel_basis:
        if _gf2_dot(b, bits) == 1:
            odd_anchor = b
            _maybe_add(b)
    if odd_anchor is not None:
        for b in kernel_basis:
            if _gf2_dot(b, bits) == 0:
                _maybe_add([x ^ y for x, y in zip(b, odd_anchor)])

    if d0.rows > 0 and all(sum(row) == 2 for row in d0.data):
        endpoints: list[tuple[int, int]] = []
        adj: list[list[tuple[int, int]]] = [[] for _ in range(d0.cols)]
        for e_idx, row in enumerate(d0.data):
            verts = [idx for idx, val in enumerate(row) if val == 1]
            u, v = verts[0], verts[1]
            endpoints.append((u, v))
            adj[u].append((v, e_idx))
            adj[v].append((u, e_idx))
        for e_idx in range(d0.rows):
            cyc = _shortest_odd_cycle_for_edge(e_idx, endpoints, adj, bits, d0.rows)
            if cyc is not None:
                _maybe_add(cyc)

    if len(kernel_basis) <= 7:
        k_dim = len(kernel_basis)
        for mask in range(1, 1 << k_dim):
            comb = [0] * d0.rows
            for bit_idx in range(k_dim):
                if (mask >> bit_idx) & 1:
                    row_b = kernel_basis[bit_idx]
                    for e in range(d0.rows):
                        comb[e] ^= row_b[e]
            _maybe_add(comb)

    return cycles


def _simplex_pivot(
    tableau: list[list[Fraction]],
    cost: list[Fraction],
    basis: list[int],
    row: int,
    col: int,
) -> None:
    piv = tableau[row][col]
    inv = Fraction(1) / piv
    tableau[row] = [entry * inv for entry in tableau[row]]
    piv_row = tableau[row]
    for i, target in enumerate(tableau):
        if i != row and target[col] != 0:
            factor = target[col]
            for j in range(len(target)):
                target[j] -= factor * piv_row[j]
    if cost[col] != 0:
        factor = cost[col]
        for j in range(len(cost)):
            cost[j] -= factor * piv_row[j]
    basis[row] = col


def _run_simplex(
    tableau: list[list[Fraction]],
    cost: list[Fraction],
    basis: list[int],
    eligible: int,
) -> None:
    rhs = len(cost) - 1
    while True:
        entering = None
        for j in range(eligible):
            if cost[j] < 0:
                entering = j
                break
        if entering is None:
            return
        leaving = None
        best_ratio: Optional[Fraction] = None
        for i, row in enumerate(tableau):
            coeff = row[entering]
            if coeff <= 0:
                continue
            ratio = row[rhs] / coeff
            if (
                leaving is None
                or ratio < best_ratio
                or (ratio == best_ratio and basis[i] < basis[leaving])
            ):
                leaving = i
                best_ratio = ratio
        if leaving is None:
            raise ValueError("Linear program is unbounded")
        _simplex_pivot(tableau, cost, basis, leaving, entering)


def _solve_standard_min_lp(
    objective: list[Fraction],
    constraints: list[list[Fraction]],
    rhs: list[Fraction],
) -> tuple[Fraction, list[Fraction]]:
    """Exact two-phase Bland-rule rational simplex for min c^T x s.t. Ax = b, x >= 0."""
    n = len(objective)
    m = len(constraints)
    if m == 0:
        return Fraction(0), [Fraction(0)] * n

    tableau: list[list[Fraction]] = []
    for i in range(m):
        row = [Fraction(x) for x in constraints[i]]
        b = Fraction(rhs[i])
        if b < 0:
            b = -b
            row = [-x for x in row]
        row.extend([Fraction(0)] * m)
        row[n + i] = Fraction(1)
        row.append(b)
        tableau.append(row)
    basis = list(range(n, n + m))

    phase1_cost = [Fraction(0)] * (n + m + 1)
    for row in tableau:
        for j in range(n):
            phase1_cost[j] -= row[j]
        phase1_cost[n + m] -= row[n + m]

    _run_simplex(tableau, phase1_cost, basis, n + m)
    if phase1_cost[n + m] != 0:
        raise ValueError("Linear program is infeasible")

    r = 0
    while r < len(tableau):
        if basis[r] >= n:
            pivot_col = next((j for j in range(n) if tableau[r][j] != 0), None)
            if pivot_col is not None:
                _simplex_pivot(tableau, phase1_cost, basis, r, pivot_col)
            else:
                tableau.pop(r)
                basis.pop(r)
                continue
        r += 1

    for row in tableau:
        b_val = row.pop()
        del row[n:]
        row.append(b_val)

    phase2_cost = [Fraction(c) for c in objective] + [Fraction(0)]
    for row, basic in zip(tableau, basis):
        if phase2_cost[basic] != 0:
            factor = phase2_cost[basic]
            for j in range(len(phase2_cost)):
                phase2_cost[j] -= factor * row[j]

    _run_simplex(tableau, phase2_cost, basis, n)
    x = [Fraction(0)] * n
    for row, basic in zip(tableau, basis):
        x[basic] = row[n]
    return -phase2_cost[n], x


def verify_phi1_lp_dual_witness(
    d0: GF2Matrix,
    residual: Sequence[int],
    cut_cycles: Sequence[Sequence[int]],
    dual_y: Sequence[Fraction],
    primal_omega: Sequence[Fraction],
) -> tuple[bool, Fraction, tuple[Fraction, ...]]:
    """Independently verify exact rational primal-dual witness for the GF(2) odd-cut LP."""
    bits = [_require_strict_int_bit(x) for x in residual]
    num_edges = d0.rows
    if len(bits) != num_edges or len(primal_omega) != num_edges or len(cut_cycles) != len(dual_y):
        return False, Fraction(0), ()

    d0_t = d0.transpose()
    z_vec = [Fraction(0)] * num_edges
    omega_q = []
    for w in primal_omega:
        if isinstance(w, (float, bool)):
            raise TypeError("LP witness coordinates cannot be floats or booleans")
        wq = Fraction(w)
        if wq < 0:
            return False, Fraction(0), ()
        omega_q.append(wq)

    for c_row, y_val in zip(cut_cycles, dual_y):
        if isinstance(y_val, (float, bool)):
            raise TypeError("Dual multipliers cannot be floats or booleans")
        yq = Fraction(y_val)
        if yq < 0 or len(c_row) != num_edges:
            return False, Fraction(0), ()
        c_bits = []
        for entry in c_row:
            if type(entry) is not int or entry not in (0, 1):
                return False, Fraction(0), ()
            c_bits.append(int(entry))
        if any(b != 0 for b in d0_t.mat_vec_mul(c_bits)):
            return False, Fraction(0), ()
        if _gf2_dot(c_bits, bits) != 1:
            return False, Fraction(0), ()
        cut_lhs = sum((omega_q[e] for e in range(num_edges) if c_bits[e] == 1), Fraction(0))
        if cut_lhs < 1:
            return False, Fraction(0), ()
        for e in range(num_edges):
            if c_bits[e] == 1:
                z_vec[e] += yq

    if any(ze < 0 or ze > 1 for ze in z_vec):
        return False, Fraction(0), ()

    primal_obj = sum(omega_q, Fraction(0))
    dual_obj = sum((Fraction(y) for y in dual_y), Fraction(0))
    if primal_obj != dual_obj:
        return False, primal_obj - dual_obj, tuple(z_vec)
    return True, Fraction(0), tuple(z_vec)


def certify_coset_weight_lp_dual(
    d0_rows: list[list[int]],
    d1_rows: list[list[int]],
    residual: list[int],
    budget: int = DEFAULT_BUDGET,
) -> Phi1LpDualReceipt:
    """Solve exact rational odd-parity-cut LP relaxation for Phi_1([r]) and compare to Gray-code cap."""
    d0 = GF2Matrix(d0_rows)
    d1 = GF2Matrix(d1_rows, cols=d0.rows)
    for col in d0.transpose().data:
        if any(bit != 0 for bit in d1.mat_vec_mul(col)):
            raise ValueError("Complex is not nilpotent (d1 * d0 != 0)")
    bits = [_require_strict_int_bit(x) for x in residual]
    if len(bits) != d0.rows:
        raise ValueError(f"residual length ({len(bits)}) must equal d0 rows ({d0.rows})")

    projection = l1_harmonic_projection(d0_rows, bits, budget=budget)
    cycles = extract_odd_parity_cycles(d0, bits, d1)
    num_edges = d0.rows

    if not cycles:
        lp_val = Fraction(0)
        dual_y: tuple[Fraction, ...] = ()
        primal_omega = (Fraction(0),) * num_edges
        z_vec = (Fraction(0),) * num_edges
        verified = True
        duality_gap = Fraction(0)
    else:
        num_cuts = len(cycles)
        p_obj = [Fraction(1)] * num_edges + [Fraction(0)] * num_cuts
        p_rows: list[list[Fraction]] = []
        p_rhs: list[Fraction] = []
        for i, cyc in enumerate(cycles):
            row = [Fraction(cyc[e]) for e in range(num_edges)] + [Fraction(0)] * num_cuts
            row[num_edges + i] = Fraction(-1)
            p_rows.append(row)
            p_rhs.append(Fraction(1))
        primal_obj, p_sol = _solve_standard_min_lp(p_obj, p_rows, p_rhs)
        primal_omega = tuple(p_sol[:num_edges])

        d_obj = [Fraction(-1)] * num_cuts + [Fraction(0)] * num_edges
        d_rows: list[list[Fraction]] = []
        d_rhs: list[Fraction] = []
        for e in range(num_edges):
            row = [Fraction(cycles[i][e]) for i in range(num_cuts)] + [Fraction(0)] * num_edges
            row[num_cuts + e] = Fraction(1)
            d_rows.append(row)
            d_rhs.append(Fraction(1))
        neg_dual_obj, d_sol = _solve_standard_min_lp(d_obj, d_rows, d_rhs)
        dual_obj = -neg_dual_obj
        dual_y = tuple(d_sol[:num_cuts])
        if primal_obj != dual_obj:
            raise ValueError(f"Exact rational LP duality gap nonzero: {primal_obj} vs {dual_obj}")
        lp_val = dual_obj
        verified, duality_gap, z_vec = verify_phi1_lp_dual_witness(
            d0, bits, cycles, dual_y, primal_omega
        )
        if not verified:
            raise ValueError("Constructed LP dual witness failed independent verification")

    lp_ceil = _fraction_ceil(lp_val)
    lp_certifies = lp_ceil == projection.weight
    exact_gap = Fraction(projection.weight) - lp_val

    return Phi1LpDualReceipt(
        lp_lower_bound=lp_val,
        lp_ceiling=lp_ceil,
        coset_upper_bound=projection.weight,
        coset_search_exact=projection.exact,
        lp_certifies_exact=lp_certifies,
        exact_gap=exact_gap,
        duality_gap=duality_gap,
        dual_y=dual_y,
        dual_edge_weights=z_vec,
        cut_cycles=tuple(cycles),
        primal_omega=primal_omega,
        dual_verified=verified,
        authority_effect="None",
    )
