"""
majorana_f2_trichotomy.py — GF(2) Cochain Complex, Residual Trichotomy & Tetron Carrier.

Origin: papers/core/majorana/the_majorana_problem.md
Claim: urn:omega:fqm:majorana:maj-c2-f2-trichotomy:v1
AuthorityEffect: None.

Mechanizes:
1. GF(2) matrix arithmetic, products, and Gaussian solves.
2. Discrete cochain complex coboundary nilpotency d1 * d0 = 0 (mod 2) with strict refusal.
3. Residual classification into Exact, ClosedResidual, or OpenObstruction (Claim MAJ-C2).
4. 2D Tetron-array carriers on Disk (H1=0), Cylinder (H1=1), and Torus (H1=2).
5. Norm equivalence on binary carriers: ||v||_p^p = wt(v) (Claim MAJ-C17).
6. Quotient mass coset weight Phi_1([r]) under declared caller budget.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from collections import deque
from typing import Dict, List, Optional, Sequence, Tuple
import numpy as np


# The host wire refuses a count above 1_000_000. 2**20 does not cross it.
_CLASSIFY_BUDGET = 1_000_000


class TrichotomyClass(Enum):
    EXACT = "Exact"
    CLOSED_RESIDUAL = "ClosedResidual"
    OPEN_OBSTRUCTION = "OpenObstruction"
    REPRESENTATION_INVALID = "RepresentationInvalid"


def _stored_bit(value: object) -> int:
    if isinstance(value, bool):
        return int(value)
    if isinstance(value, (int, np.integer)):
        return int(value) & 1
    raise TypeError("GF(2) entries must be integers, not floats")


def _vector_bits(vec: np.ndarray | Tuple[int, ...] | List[int]) -> List[int]:
    if isinstance(vec, np.ndarray):
        if vec.dtype.kind == "f":
            raise TypeError("GF(2) vectors must be integers, not floats")
        return [_stored_bit(value) for value in vec.reshape(-1).tolist()]
    return [_stored_bit(value) for value in vec]


@dataclass(frozen=True)
class GF2Matrix:
    """Public GF(2) carrier. Rank, products, and solves via exact modulo 2 arithmetic."""
    rows: int
    cols: int
    data: Tuple[Tuple[int, ...], ...]

    @classmethod
    def from_array(cls, arr: np.ndarray | List[List[int]]) -> GF2Matrix:
        if isinstance(arr, np.ndarray):
            if arr.ndim != 2:
                raise ValueError("GF(2) matrix must be two-dimensional")
            if arr.dtype.kind == "f":
                raise TypeError("GF(2) entries must be integers, not floats")
            raw = arr.tolist()
        else:
            raw = arr
        rows = []
        for row in raw:
            if isinstance(row, (str, bytes)):
                raise TypeError("GF(2) matrix row must be a sequence of bits")
            rows.append(tuple(_stored_bit(value) for value in row))
        cols = len(rows[0]) if rows else 0
        if any(len(row) != cols for row in rows):
            raise ValueError("All matrix rows must have equal length")
        return cls(rows=len(rows), cols=cols, data=tuple(rows))

    def to_array(self) -> np.ndarray:
        return np.array(self.data, dtype=int)

    def matmul(self, other: GF2Matrix) -> GF2Matrix:
        if self.cols != other.rows:
            raise ValueError(f"Shape mismatch: ({self.rows}, {self.cols}) x ({other.rows}, {other.cols})")
        res = []
        for r in range(self.rows):
            row_vals = []
            for c in range(other.cols):
                val = 0
                for k in range(self.cols):
                    val ^= (self.data[r][k] & other.data[k][c])
                row_vals.append(val & 1)
            res.append(tuple(row_vals))
        return GF2Matrix(rows=self.rows, cols=other.cols, data=tuple(res))

    def matvec(self, vec: Tuple[int, ...] | np.ndarray) -> np.ndarray:
        bits = _vector_bits(vec)
        if len(bits) != self.cols:
            raise ValueError(f"Vector length {len(bits)} does not match matrix columns {self.cols}")
        res = []
        for row in self.data:
            val = 0
            for a, b in zip(row, bits):
                val ^= (a & b)
            res.append(val & 1)
        return np.asarray(res, dtype=int)

    def rank(self) -> int:
        m = [list(r) for r in self.data]
        row = 0
        for col in range(self.cols):
            piv = None
            for r in range(row, self.rows):
                if m[r][col] == 1:
                    piv = r
                    break
            if piv is None:
                continue
            m[row], m[piv] = m[piv], m[row]
            for r in range(self.rows):
                if r != row and m[r][col] == 1:
                    for c in range(self.cols):
                        m[r][c] ^= m[row][c]
            row += 1
            if row == self.rows:
                break
        return row

    def solve(self, rhs: np.ndarray | Tuple[int, ...]) -> Optional[np.ndarray]:
        """Solve Ax = b over GF(2) via augmented Gaussian elimination."""
        bits = _vector_bits(rhs)
        if len(bits) != self.rows:
            return None
        m = [list(self.data[r]) + [bits[r]] for r in range(self.rows)]
        row = 0
        pivots = []
        for col in range(self.cols):
            piv = None
            for r in range(row, self.rows):
                if m[r][col] == 1:
                    piv = r
                    break
            if piv is None:
                continue
            m[row], m[piv] = m[piv], m[row]
            pivots.append((row, col))
            for r in range(self.rows):
                if r != row and m[r][col] == 1:
                    for c in range(self.cols + 1):
                        m[r][c] ^= m[row][c]
            row += 1
            if row == self.rows:
                break
        for r in range(self.rows):
            if all(m[r][c] == 0 for c in range(self.cols)) and m[r][self.cols] == 1:
                return None
        sol = [0] * self.cols
        for r, col in pivots:
            sol[col] = m[r][self.cols]
        return np.asarray(sol, dtype=int)

    def transpose(self) -> GF2Matrix:
        if self.rows == 0:
            return GF2Matrix(rows=self.cols, cols=0, data=tuple(() for _ in range(self.cols)))
        transposed = tuple(
            tuple(self.data[r][c] for r in range(self.rows))
            for c in range(self.cols)
        )
        return GF2Matrix(rows=self.cols, cols=self.rows, data=transposed)

    def kernel_basis(self) -> List[Tuple[int, ...]]:
        """Exact basis of ker(self) over GF(2) via RREF."""
        m = [list(r) for r in self.data]
        row = 0
        pivots: List[Tuple[int, int]] = []
        pivot_cols = set()
        for col in range(self.cols):
            piv = None
            for r in range(row, self.rows):
                if m[r][col] == 1:
                    piv = r
                    break
            if piv is None:
                continue
            m[row], m[piv] = m[piv], m[row]
            pivots.append((row, col))
            pivot_cols.add(col)
            for r in range(self.rows):
                if r != row and m[r][col] == 1:
                    for c in range(self.cols):
                        m[r][c] ^= m[row][c]
            row += 1
            if row == self.rows:
                break
        basis: List[Tuple[int, ...]] = []
        for free in range(self.cols):
            if free in pivot_cols:
                continue
            vec = [0] * self.cols
            vec[free] = 1
            for r, pcol in pivots:
                vec[pcol] = m[r][free]
            basis.append(tuple(vec))
        return basis


@dataclass
class F2CochainComplex:
    """Finite cochain complex C0 -> C1 -> C2 over GF(2)."""
    n0: int
    n1: int
    n2: int
    d0: GF2Matrix
    d1: GF2Matrix

    def is_nilpotent(self) -> bool:
        """Verify d1 * d0 = 0 (mod 2) by the matrix product."""
        prod = self.d1.matmul(self.d0)
        return all(bit == 0 for row in prod.data for bit in row)

    def betti_1(self) -> int:
        """dim H1 = (n1 - rank(d1)) - rank(d0)."""
        if not self.is_nilpotent():
            raise ValueError("Complex is not nilpotent; H1 is undefined.")
        rank_d0 = self.d0.rank()
        rank_d1 = self.d1.rank()
        dim_ker_d1 = self.n1 - rank_d1
        return dim_ker_d1 - rank_d0


def classify_residual(
    complex: F2CochainComplex,
    omega: np.ndarray | Tuple[int, ...]
) -> Tuple[TrichotomyClass, Dict[str, object]]:
    """
    Classify an edge residual into Exact, ClosedResidual, or OpenObstruction.
    A length mismatch or a complex with d1 * d0 != 0 is RepresentationInvalid.
    """
    bits = _vector_bits(omega)
    if not complex.is_nilpotent():
        return TrichotomyClass.REPRESENTATION_INVALID, {"reason": "d1 * d0 != 0"}
    if len(bits) != complex.n1:
        return TrichotomyClass.REPRESENTATION_INVALID, {"reason": f"length mismatch: {len(bits)} != {complex.n1}"}

    syndrome = complex.d1.matvec(bits).tolist()
    syndrome_wt = int(sum(syndrome))
    if syndrome_wt > 0:
        return TrichotomyClass.OPEN_OBSTRUCTION, {
            "syndrome": syndrome,
            "syndrome_weight": syndrome_wt,
        }

    alpha = complex.d0.solve(bits)
    if alpha is not None:
        alpha_bits = [int(entry) for entry in alpha]
        return TrichotomyClass.EXACT, {
            "gauge_potential": alpha_bits,
            "gauge_weight": int(sum(alpha_bits)),
        }

    return TrichotomyClass.CLOSED_RESIDUAL, {
        "homology_class": "non_trivial",
        "syndrome_weight": 0,
        "native_terminal": "ClosedResidual",
    }


@dataclass
class TetronCarrier:
    """Represents a 2D surface carrier of Majorana tetron cells."""
    topology: str
    rows: int
    cols: int
    complex: F2CochainComplex
    h1_dim: int
    code_distance: Optional[int]


def build_tetron_carrier(topology: str, rows: int, cols: int) -> TetronCarrier:
    """
    Construct a 2D surface carrier of Majorana tetron cells over GF(2).
    """
    topo = topology.strip().lower()
    if topo == "disk":
        wrap_r, wrap_c = False, False
        h1_dim = 0
        code_dist = None
    elif topo == "cylinder":
        wrap_r, wrap_c = False, True
        h1_dim = 1
        code_dist = rows + 1
    elif topo == "torus":
        wrap_r, wrap_c = True, True
        h1_dim = 2
        code_dist = min(rows, cols)
    else:
        raise ValueError(f"Unknown topology: {topology}")

    vrows = rows if wrap_r else rows + 1
    vcols = cols if wrap_c else cols + 1
    num_mzm = vrows * vcols

    def mzm(i: int, j: int) -> int:
        return (i % vrows) * vcols + (j % vcols)

    d0_rows: list[list[int]] = []

    def add_channel(u: int, v: int) -> int:
        row = [0] * num_mzm
        row[u] ^= 1
        row[v] ^= 1
        d0_rows.append(row)
        return len(d0_rows) - 1

    h_span = vcols if wrap_c else vcols - 1
    horizontal = [[-1] * h_span for _ in range(vrows)]
    for i in range(vrows):
        for j in range(h_span):
            horizontal[i][j] = add_channel(mzm(i, j), mzm(i, j + 1))

    v_span = vrows if wrap_r else vrows - 1
    vertical = [[-1] * vcols for _ in range(v_span)]
    for i in range(v_span):
        for j in range(vcols):
            vertical[i][j] = add_channel(mzm(i, j), mzm(i + 1, j))

    num_channels = len(d0_rows)

    d1_rows: list[list[int]] = []
    for i in range(rows):
        for j in range(cols):
            row = [0] * num_channels
            j_next = (j + 1) % vcols if wrap_c else j + 1
            i_next = (i + 1) % vrows if wrap_r else i + 1
            row[horizontal[i][j]] ^= 1
            row[vertical[i][j_next]] ^= 1
            row[horizontal[i_next][j]] ^= 1
            row[vertical[i][j]] ^= 1
            d1_rows.append(row)

    num_islands = len(d1_rows)

    d0 = GF2Matrix.from_array(d0_rows)
    d1 = GF2Matrix.from_array(d1_rows)

    return TetronCarrier(
        topology=topo,
        rows=rows,
        cols=cols,
        complex=F2CochainComplex(n0=num_mzm, n1=num_channels, n2=num_islands, d0=d0, d1=d1),
        h1_dim=h1_dim,
        code_distance=code_dist,
    )


def logical_representative(
    carrier: TetronCarrier,
    axis: str = "column",
    index: int = 0,
) -> np.ndarray:
    """
    Address one logical 1-cochain on the tetron channel layout.
    - axis='column': all horizontal channels in column slot `index`.
    - axis='row': all vertical channels in row slot `index`.
    """
    res = np.zeros(carrier.complex.n1, dtype=int)
    rows, cols = carrier.rows, carrier.cols
    h_rows = rows if carrier.topology == "torus" else rows + 1
    n_h = h_rows * cols

    if axis == "column":
        col_slot = index % cols
        for r in range(h_rows):
            h_idx = r * cols + col_slot
            res[h_idx] = 1
    elif axis == "row":
        row_slot = index % rows
        for c in range(cols):
            v_idx = n_h + (row_slot * cols + c)
            res[v_idx] = 1
    else:
        raise ValueError(f"axis must be 'row' or 'column', got {axis}")
    return res


def compute_coset_weight(
    cochain: F2CochainComplex,
    residual: np.ndarray,
    budget_max: int = 1_000_000
) -> Tuple[int, bool]:
    """
    Compute minimal Hamming weight Phi_1([r]) = min_{alpha} wt(residual ^ d0 * alpha)
    and exactness within budget_max.
    """
    bits = _vector_bits(residual)
    m = [list(r) for r in cochain.d0.data]
    pivots = []
    row = 0
    for col in range(cochain.d0.cols):
        piv = None
        for r in range(row, cochain.d0.rows):
            if m[r][col] == 1:
                piv = r
                break
        if piv is None:
            continue
        m[row], m[piv] = m[piv], m[row]
        pivots.append(col)
        for r in range(cochain.d0.rows):
            if r != row and m[r][col] == 1:
                for c in range(cochain.d0.cols):
                    m[r][c] ^= m[row][c]
        row += 1
        if row == cochain.d0.rows:
            break

    k = len(pivots)
    total_elements = 1 << k
    exact = True
    if total_elements > budget_max:
        exact = False
        limit = budget_max
    else:
        limit = total_elements

    basis_cols = [[cochain.d0.data[r][c] for r in range(cochain.d0.rows)] for c in pivots]

    min_wt = sum(bits)
    curr = list(bits)
    for mask in range(1, limit):
        diff = mask ^ (mask - 1)
        flipped = diff.bit_length() - 1
        if flipped < k:
            b_col = basis_cols[flipped]
            for r in range(cochain.d0.rows):
                curr[r] ^= b_col[r]
            wt = sum(curr)
            if wt < min_wt:
                min_wt = wt

    return min_wt, exact


def verify_norm_equivalence(vector: np.ndarray | List[int]) -> bool:
    """
    Verifies Theorem 6.1: on binary entries v in {0, 1}^n, ||v||_p^p = wt(v) for all p >= 1.
    """
    v = np.asarray(vector, dtype=int) % 2
    wt = int(np.sum(v))
    for p in (1, 2, 3, 4, 10):
        lp_norm_pow = int(np.sum(v ** p))
        if lp_norm_pow != wt:
            return False
    return True


@dataclass(frozen=True)
class Phi1LpDualReceipt:
    """
    Certified exact rational LP lower bound + dual witness for Phi_1([r]) over GF(2).
    AuthorityEffect: None.
    """
    lp_lower_bound: Fraction
    lp_ceiling: int
    coset_upper_bound: int
    coset_search_exact: bool
    lp_certifies_exact: bool
    exact_gap: Fraction
    duality_gap: Fraction
    dual_y: Tuple[Fraction, ...]
    dual_edge_weights: Tuple[Fraction, ...]
    cut_cycles: Tuple[Tuple[int, ...], ...]
    primal_omega: Tuple[Fraction, ...]
    dual_verified: bool
    authority_effect: str = "None"


def _fraction_ceil(val: Fraction) -> int:
    if val <= 0:
        return 0
    return (val.numerator + val.denominator - 1) // val.denominator


def _gf2_dot(a: Sequence[int], b: Sequence[int]) -> int:
    acc = 0
    for x, y in zip(a, b):
        acc ^= (x & 1) & (y & 1)
    return acc & 1


def _shortest_odd_cycle_for_edge(
    edge_idx: int,
    endpoints: List[Tuple[int, int]],
    adj: List[List[Tuple[int, int]]],
    bits: List[int],
    num_edges: int,
) -> Optional[Tuple[int, ...]]:
    u, v = endpoints[edge_idx]
    target_parity = 1 ^ bits[edge_idx]
    num_v = len(adj)
    visited = [[False, False] for _ in range(num_v)]
    parent: List[List[Optional[Tuple[int, int, int]]]] = [[None, None] for _ in range(num_v)]
    visited[u][0] = True
    queue: deque[Tuple[int, int]] = deque([(u, 0)])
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
    residual: np.ndarray | Sequence[int],
    d1: Optional[GF2Matrix] = None,
) -> List[Tuple[int, ...]]:
    """
    Collects GF(2) dual-kernel cycles c in ker(d0^T) with <c, residual> = 1 (mod 2).
    """
    bits = _vector_bits(residual)
    if len(bits) != d0.rows:
        raise ValueError(f"Residual length {len(bits)} != d0 rows {d0.rows}")

    d0_t = d0.transpose()
    kernel_basis = d0_t.kernel_basis()
    seen: set[Tuple[int, ...]] = set()
    cycles: List[Tuple[int, ...]] = []

    def _maybe_add(vec: Sequence[int]) -> None:
        bits_list: list[int] = []
        for x in vec:
            if isinstance(x, bool) or not isinstance(x, (int, np.integer)):
                raise TypeError(f"GF(2) cycle entries must be integers, got {type(x).__name__}")
            bits_list.append(int(x) & 1)
        t = tuple(bits_list)
        if len(t) != d0.rows or sum(t) == 0:
            return
        if _gf2_dot(t, bits) != 1:
            return
        if any(b != 0 for b in d0_t.matvec(t).tolist()):
            return
        if t not in seen:
            seen.add(t)
            cycles.append(t)

    if d1 is not None and d1.cols == d0.rows:
        for row in d1.data:
            _maybe_add(row)

    odd_anchor: Optional[Tuple[int, ...]] = None
    for b in kernel_basis:
        if _gf2_dot(b, bits) == 1:
            odd_anchor = b
            _maybe_add(b)
    if odd_anchor is not None:
        for b in kernel_basis:
            if _gf2_dot(b, bits) == 0:
                _maybe_add([x ^ y for x, y in zip(b, odd_anchor)])

    # For graph incidence complexes (each row of d0 has weight 2), collect shortest odd-parity cycles.
    if d0.rows > 0 and all(sum(row) == 2 for row in d0.data):
        endpoints: List[Tuple[int, int]] = []
        adj: List[List[Tuple[int, int]]] = [[] for _ in range(d0.cols)]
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

    # For small dual-kernel spaces, enumerate all odd-parity cycles for tightest LP relaxation.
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
    tableau: List[List[Fraction]],
    cost: List[Fraction],
    basis: List[int],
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
    tableau: List[List[Fraction]],
    cost: List[Fraction],
    basis: List[int],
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
    objective: List[Fraction],
    constraints: List[List[Fraction]],
    rhs: List[Fraction],
) -> Tuple[Fraction, List[Fraction]]:
    """Exact two-phase Bland-rule rational simplex for min c^T x s.t. Ax = b, x >= 0."""
    n = len(objective)
    m = len(constraints)
    if m == 0:
        return Fraction(0), [Fraction(0)] * n

    tableau: List[List[Fraction]] = []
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
    residual: np.ndarray | Sequence[int],
    cut_cycles: Sequence[Sequence[int]],
    dual_y: Sequence[Fraction],
    primal_omega: Sequence[Fraction],
) -> Tuple[bool, Fraction, Tuple[Fraction, ...]]:
    """
    Independently verifies an exact rational primal-dual witness for the GF(2) odd-cut LP:
    - Each cut c_i is in ker_{F2}(d0^T) and <c_i, residual> = 1 (mod 2).
    - y >= 0, omega >= 0, C omega >= 1.
    - z = C^T y satisfies 0 <= z_e <= 1 (so ||z||_inf <= 1).
    - Exact zero duality gap: sum(y) == sum(omega).
    """
    bits = _vector_bits(residual)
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
            if isinstance(entry, (float, bool)) or int(entry) not in (0, 1):
                return False, Fraction(0), ()
            c_bits.append(int(entry))
        if any(b != 0 for b in d0_t.matvec(c_bits).tolist()):
            return False, Fraction(0), ()
        if _gf2_dot(c_bits, bits) != 1:
            return False, Fraction(0), ()
        cut_lhs = sum(omega_q[e] for e in range(num_edges) if c_bits[e] == 1)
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
    cochain: F2CochainComplex,
    residual: np.ndarray | Sequence[int],
    budget_max: int = 1_000_000,
) -> Phi1LpDualReceipt:
    """
    Solves the exact rational odd-parity-cut LP relaxation for Phi_1([r]) and compares
    ceil(Phi_1^LP) against the capped Gray-code coset upper bound Phi_1^bound.
    """
    if not cochain.is_nilpotent():
        raise ValueError("Complex is not nilpotent (d1 * d0 != 0)")
    bits = _vector_bits(residual)
    if len(bits) != cochain.n1:
        raise ValueError(f"Residual length {len(bits)} != {cochain.n1}")

    upper_bound, search_exact = compute_coset_weight(cochain, np.asarray(bits, dtype=int), budget_max=budget_max)
    cycles = extract_odd_parity_cycles(cochain.d0, bits, cochain.d1)
    num_edges = cochain.n1

    if not cycles:
        lp_val = Fraction(0)
        dual_y: Tuple[Fraction, ...] = ()
        primal_omega = (Fraction(0),) * num_edges
        z_vec = (Fraction(0),) * num_edges
        verified = True
        duality_gap = Fraction(0)
    else:
        num_cuts = len(cycles)
        # Primal: min sum omega_e s.t. C omega - s = 1, omega >= 0, s >= 0
        p_obj = [Fraction(1)] * num_edges + [Fraction(0)] * num_cuts
        p_rows: List[List[Fraction]] = []
        p_rhs: List[Fraction] = []
        for i, cyc in enumerate(cycles):
            row = [Fraction(cyc[e]) for e in range(num_edges)] + [Fraction(0)] * num_cuts
            row[num_edges + i] = Fraction(-1)
            p_rows.append(row)
            p_rhs.append(Fraction(1))
        primal_obj, p_sol = _solve_standard_min_lp(p_obj, p_rows, p_rhs)
        primal_omega = tuple(p_sol[:num_edges])

        # Dual: max sum y_i s.t. C^T y + u = 1, y >= 0, u >= 0
        d_obj = [Fraction(-1)] * num_cuts + [Fraction(0)] * num_edges
        d_rows: List[List[Fraction]] = []
        d_rhs: List[Fraction] = []
        for e in range(num_edges):
            row = [Fraction(cycles[i][e]) for i in range(num_cuts)] + [Fraction(0)] * num_edges
            row[num_cuts + e] = Fraction(1)
            d_rows.append(row)
            d_rhs.append(Fraction(1))
        neg_dual_obj, d_sol = _solve_standard_min_lp(d_obj, d_rows, d_rhs)
        dual_obj = -neg_dual_obj
        dual_y = tuple(d_sol[:num_cuts])
        if primal_obj != dual_obj:
            raise AssertionError(f"Exact rational LP duality gap nonzero: {primal_obj} vs {dual_obj}")
        lp_val = dual_obj
        verified, duality_gap, z_vec = verify_phi1_lp_dual_witness(
            cochain.d0, bits, cycles, dual_y, primal_omega
        )
        if not verified:
            raise AssertionError("Constructed LP dual witness failed independent verification")

    lp_ceil = _fraction_ceil(lp_val)
    lp_certifies = lp_ceil == upper_bound
    exact_gap = Fraction(upper_bound) - lp_val

    return Phi1LpDualReceipt(
        lp_lower_bound=lp_val,
        lp_ceiling=lp_ceil,
        coset_upper_bound=upper_bound,
        coset_search_exact=search_exact,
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
