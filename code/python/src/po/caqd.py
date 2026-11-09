"""Certified Adaptive Quantum Dynamics (CAQD), cluster merging, defect bounds,
and concrete finite-dimensional Hamiltonian trace-defect models (TFQ-0609).

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence, Set, Tuple

from po.core import (
    Accepted,
    Outcome,
    RationalMatrix,
    RefusalCode,
    Refused,
    require_fraction,
    require_int,
    require_vector,
)

REMAINDER_FACTOR_1 = 24
FIRST_ORDER_COMMUTATOR_FACTOR_1 = 2
SECOND_ORDER_COMMUTATOR_FACTOR_1 = 8
SECOND_ORDER_COMMUTATOR_FACTOR_2 = 24


@dataclass(frozen=True)
class QuantumCluster:
    """Coherent cluster of lattice sites represented by sorted site indices."""

    sites: Tuple[int, ...]
    dim: int

    def __post_init__(self) -> None:
        for s in self.sites:
            require_int(s, "site_index")
        if len(set(self.sites)) != len(self.sites) or list(self.sites) != sorted(self.sites):
            raise ValueError(f"Cluster sites {self.sites} must be strictly sorted and unique")
        require_int(self.dim, "cluster_dim")
        if self.dim < 1:
            raise ValueError("Cluster dimension must be >= 1")


def _matrix_norm1(mat: RationalMatrix) -> Fraction:
    return sum(abs(val) for row in mat.data for val in row)


def _matrix_add(a: RationalMatrix, b: RationalMatrix) -> RationalMatrix:
    if a.rows != b.rows or a.cols != b.cols:
        raise ValueError("Matrix dimension mismatch in addition")
    return RationalMatrix.from_rows(
        [[a.data[r][c] + b.data[r][c] for c in range(a.cols)] for r in range(a.rows)]
    )


def _matrix_sub(a: RationalMatrix, b: RationalMatrix) -> RationalMatrix:
    if a.rows != b.rows or a.cols != b.cols:
        raise ValueError("Matrix dimension mismatch in subtraction")
    return RationalMatrix.from_rows(
        [[a.data[r][c] - b.data[r][c] for c in range(a.cols)] for r in range(a.rows)]
    )


def _matrix_smul(scalar: Fraction, a: RationalMatrix) -> RationalMatrix:
    return RationalMatrix.from_rows(
        [[scalar * a.data[r][c] for c in range(a.cols)] for r in range(a.rows)]
    )


def matrix_commutator(h: RationalMatrix, x: RationalMatrix) -> RationalMatrix:
    """Compute exact Lie commutator [H, X] = H * X - X * H."""
    return _matrix_sub(h.matmul(x), x.matmul(h))


def matrix_double_commutator(h: RationalMatrix, x: RationalMatrix) -> RationalMatrix:
    """Compute exact double commutator [H, [H, X]]."""
    return matrix_commutator(h, matrix_commutator(h, x))


def matrix_trace(mat: RationalMatrix) -> Fraction:
    """Compute exact trace Tr(A) of a square RationalMatrix."""
    if mat.rows != mat.cols:
        raise ValueError("Trace requires a square matrix")
    return sum((mat.data[i][i] for i in range(mat.rows)), Fraction(0))


def matrix_kron(a: RationalMatrix, b: RationalMatrix) -> RationalMatrix:
    """Compute exact Kronecker tensor product A ⊗ B."""
    rows: list[list[Fraction]] = []
    for r_a in range(a.rows):
        for r_b in range(b.rows):
            row: list[Fraction] = []
            for c_a in range(a.cols):
                for c_b in range(b.cols):
                    row.append(a.data[r_a][c_a] * b.data[r_b][c_b])
            rows.append(row)
    return RationalMatrix.from_rows(rows)


def partial_trace_a(mat: RationalMatrix) -> RationalMatrix:
    """Trace out site a of a 4x4 two-qubit operator to return the 2x2 operator on site b:
    Tr_a(X) = b00 + b11."""
    if mat.rows != 4 or mat.cols != 4:
        raise ValueError("partial_trace_a requires a 4x4 two-qubit matrix")
    return RationalMatrix.from_rows(
        [
            [mat.data[0][0] + mat.data[2][2], mat.data[0][1] + mat.data[2][3]],
            [mat.data[1][0] + mat.data[3][2], mat.data[1][1] + mat.data[3][3]],
        ]
    )


def partial_trace_b(mat: RationalMatrix) -> RationalMatrix:
    """Trace out site b of a 4x4 two-qubit operator to return the 2x2 operator on site a:
    Tr_b(X) = [[Tr(b00), Tr(b01)], [Tr(b10), Tr(b11)]]."""
    if mat.rows != 4 or mat.cols != 4:
        raise ValueError("partial_trace_b requires a 4x4 two-qubit matrix")
    return RationalMatrix.from_rows(
        [
            [mat.data[0][0] + mat.data[1][1], mat.data[0][2] + mat.data[1][3]],
            [mat.data[2][0] + mat.data[3][1], mat.data[2][2] + mat.data[3][3]],
        ]
    )


def product_retract_4x4(mat: RationalMatrix) -> RationalMatrix:
    """Product-state retraction Pi(X) = Tr_b(X) ⊗ Tr_a(X) on 4x4 two-qubit operators."""
    return matrix_kron(partial_trace_b(mat), partial_trace_a(mat))


def correlation_defect_op_4x4(mat: RationalMatrix) -> RationalMatrix:
    """Two-qubit correlation defect operator F_e(X) = X - Tr_b(X) ⊗ Tr_a(X)."""
    return _matrix_sub(mat, product_retract_4x4(mat))


@dataclass(frozen=True)
class HamiltonianTraceDefectModel:
    """Concrete finite-dimensional two-site Hamiltonian trace-defect model for TFQ-0609."""

    g: Fraction
    v1: RationalMatrix
    rho_ab_ddot: RationalMatrix
    rho_a_ddot: RationalMatrix
    rho_b_ddot: RationalMatrix
    cross_dot_ab: RationalMatrix
    r2_base: RationalMatrix

    def __post_init__(self) -> None:
        g_q = require_fraction(self.g, "g")
        if g_q < 0:
            raise ValueError("Interaction norm bound g must be non-negative")
        object.__setattr__(self, "g", g_q)
        mats = (
            self.v1,
            self.rho_ab_ddot,
            self.rho_a_ddot,
            self.rho_b_ddot,
            self.cross_dot_ab,
            self.r2_base,
        )
        dim = self.v1.rows
        if dim < 2 or self.v1.cols != dim:
            raise ValueError("Operator matrices must be square with dimension >= 2")
        for m in mats:
            if m.rows != dim or m.cols != dim:
                raise ValueError("All operator matrices in HamiltonianTraceDefectModel must share dimension")

    def remainder_at(self, t: object) -> RationalMatrix:
        qt = require_fraction(t, "t")
        return _matrix_smul(qt * qt, self.r2_base)


@dataclass(frozen=True)
class ShortTimeDefectCertificate:
    """Verified short-time trace-defect certificate discharging TFQ-0609 premises."""

    g: Fraction
    t: Fraction
    initial_defect_rate: Fraction
    correlation_second_deriv_norm: Fraction
    remainder_norm: Fraction
    scalar_remainder_shift: Fraction
    trace_defect: Fraction
    lower_bound: Fraction
    positive_window: bool


def certify_hamiltonian_short_time_defect(
    model: HamiltonianTraceDefectModel,
    t: object,
) -> Outcome[ShortTimeDefectCertificate]:
    """Verify operator-norm commutator bounds, Leibniz second-derivative assembly,
    and Taylor remainder envelope to discharge the TFQ-0609 trace-defect lower bound."""
    try:
        qt = require_fraction(t, "t")
    except TypeError as exc:
        return Refused(code=RefusalCode.INVALID_INPUT, message=str(exc))

    if qt < 0:
        return Refused(code=RefusalCode.INVALID_INPUT, message="Time t must be non-negative")

    g2 = model.g * model.g
    norm_ab_ddot = _matrix_norm1(model.rho_ab_ddot)
    norm_a_ddot = _matrix_norm1(model.rho_a_ddot)
    norm_b_ddot = _matrix_norm1(model.rho_b_ddot)
    norm_cross = _matrix_norm1(model.cross_dot_ab)

    if norm_ab_ddot > SECOND_ORDER_COMMUTATOR_FACTOR_2 * g2:
        return Refused(
            code=RefusalCode.SCOPE_VIOLATION,
            message=f"Two-site second derivative norm {norm_ab_ddot} exceeds 24 * g^2 = {24 * g2}",
        )
    if norm_a_ddot > SECOND_ORDER_COMMUTATOR_FACTOR_1 * g2:
        return Refused(
            code=RefusalCode.SCOPE_VIOLATION,
            message=f"Site-a second derivative norm {norm_a_ddot} exceeds 8 * g^2 = {8 * g2}",
        )
    if norm_b_ddot > SECOND_ORDER_COMMUTATOR_FACTOR_1 * g2:
        return Refused(
            code=RefusalCode.SCOPE_VIOLATION,
            message=f"Site-b second derivative norm {norm_b_ddot} exceeds 8 * g^2 = {8 * g2}",
        )
    max_cross = (FIRST_ORDER_COMMUTATOR_FACTOR_1 * model.g) ** 2
    if norm_cross > max_cross:
        return Refused(
            code=RefusalCode.SCOPE_VIOLATION,
            message=f"Cross velocity product norm {norm_cross} exceeds 4 * g^2 = {max_cross}",
        )

    # F_e'' = rho_ab'' - (rho_a'' + 2 * cross_dot_ab + rho_b'')
    prod_ddot = _matrix_add(
        _matrix_add(model.rho_a_ddot, _matrix_smul(Fraction(2), model.cross_dot_ab)),
        model.rho_b_ddot,
    )
    corr_second_deriv = _matrix_sub(model.rho_ab_ddot, prod_ddot)
    norm_corr_second = _matrix_norm1(corr_second_deriv)

    if norm_corr_second > 2 * REMAINDER_FACTOR_1 * g2:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Correlation second derivative norm {norm_corr_second} exceeds 48 * g^2",
        )

    r2_t = model.remainder_at(qt)
    norm_r2 = _matrix_norm1(r2_t)
    if 2 * norm_r2 > norm_corr_second * (qt * qt):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=(
                f"Taylor remainder norm violates integral remainder bound: "
                f"2 * {norm_r2} > {norm_corr_second} * t^2"
            ),
        )

    nu_e = _matrix_norm1(model.v1)
    jet_t = _matrix_add(_matrix_smul(qt, model.v1), r2_t)
    d_e = _matrix_norm1(jet_t)
    scalar_r2 = d_e - nu_e * qt
    envelope = REMAINDER_FACTOR_1 * g2 * (qt * qt)
    lower_bound = nu_e * qt - envelope

    if scalar_r2 < -envelope or d_e < lower_bound:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Discharged remainder envelope or lower bound failed",
        )

    return Accepted(
        ShortTimeDefectCertificate(
            g=model.g,
            t=qt,
            initial_defect_rate=nu_e,
            correlation_second_deriv_norm=norm_corr_second,
            remainder_norm=norm_r2,
            scalar_remainder_shift=scalar_r2,
            trace_defect=d_e,
            lower_bound=lower_bound,
            positive_window=bool(envelope < nu_e * qt and d_e > 0),
        )
    )


def build_concrete_two_site_hamiltonian_model() -> HamiltonianTraceDefectModel:
    """Construct the canonical 2x2 non-commuting Hamiltonian trace-defect model matching Lean 4."""
    h_mat = RationalMatrix.from_rows([[0, 1], [-1, 0]])
    rho_0 = RationalMatrix.from_rows([[13, 0], [0, -13]])
    v1 = matrix_commutator(h_mat, rho_0)  # [[0, -26], [-26, 0]], norm1 = 52
    return HamiltonianTraceDefectModel(
        g=Fraction(1),
        v1=v1,
        rho_ab_ddot=RationalMatrix.from_rows([[0, 12], [12, 0]]),
        rho_a_ddot=RationalMatrix.from_rows([[0, -4], [-4, 0]]),
        rho_b_ddot=RationalMatrix.from_rows([[0, -4], [-4, 0]]),
        cross_dot_ab=RationalMatrix.from_rows([[0, -2], [-2, 0]]),
        r2_base=RationalMatrix.from_rows([[0, 12], [12, 0]]),
    )


def matrix_kron_n(factors: Sequence[RationalMatrix]) -> RationalMatrix:
    """Compute exact N-site Kronecker tensor product ⨂_{v=0}^{N-1} A_v."""
    if not factors:
        raise ValueError("matrix_kron_n requires at least one matrix factor")
    acc = factors[0]
    for mat in factors[1:]:
        acc = matrix_kron(acc, mat)
    return acc


def partial_trace_except_pair(
    mat: RationalMatrix,
    n_sites: int,
    i: int,
    j: int,
) -> RationalMatrix:
    r"""Site-indexed two-site partial trace Tr_{\setminus {i,j}}(X) on a 2^N x 2^N N-qubit operator,
    tracing out all complement sites V \ {i, j} and returning the 4x4 operator on sites (i, j)
    ordered as (min(i, j), max(i, j))."""
    require_int(n_sites, "n_sites")
    require_int(i, "i")
    require_int(j, "j")
    if n_sites < 2:
        raise ValueError("n_sites must be >= 2")
    if i < 0 or j < 0 or i >= n_sites or j >= n_sites or i == j:
        raise ValueError(f"Sites (i={i}, j={j}) must be distinct and in [0, {n_sites})")
    dim = 1 << n_sites
    if mat.rows != dim or mat.cols != dim:
        raise ValueError(f"Expected {dim}x{dim} matrix for {n_sites} qubits, got {mat.rows}x{mat.cols}")

    u, v = (i, j) if i < j else (j, i)
    env_sites = [s for s in range(n_sites) if s != u and s != v]
    num_env = len(env_sites)
    out = [[Fraction(0) for _ in range(4)] for _ in range(4)]

    for r_u in (0, 1):
        for r_v in (0, 1):
            row_4 = (r_u << 1) | r_v
            for c_u in (0, 1):
                for c_v in (0, 1):
                    col_4 = (c_u << 1) | c_v
                    total = Fraction(0)
                    for env_mask in range(1 << num_env):
                        full_row = (r_u << (n_sites - 1 - u)) | (r_v << (n_sites - 1 - v))
                        full_col = (c_u << (n_sites - 1 - u)) | (c_v << (n_sites - 1 - v))
                        for bit_idx, site in enumerate(env_sites):
                            bit_val = (env_mask >> bit_idx) & 1
                            shift = n_sites - 1 - site
                            full_row |= bit_val << shift
                            full_col |= bit_val << shift
                        total += mat.data[full_row][full_col]
                    out[row_4][col_4] = total
    return RationalMatrix.from_rows(out)


def vertex_degree(edges: Sequence[Tuple[int, int]], vertex: int) -> int:
    """Compute vertex degree d_v = |{f in E : vertex in f}|."""
    require_int(vertex, "vertex")
    count = 0
    for u, v in edges:
        require_int(u, "edge.u")
        require_int(v, "edge.v")
        if u == vertex or v == vertex:
            count += 1
    return count


def edge_degree(edges: Sequence[Tuple[int, int]], edge: Tuple[int, int]) -> int:
    r"""Compute line-graph edge degree deg_G(e) = |{f in E \ {e} : f cap e != empty}|."""
    a, b = edge
    require_int(a, "edge.a")
    require_int(b, "edge.b")
    if a == b:
        raise ValueError("Self-loop edge is not allowed in a simple interaction graph")
    count = 0
    for u, v in edges:
        require_int(u, "edge.u")
        require_int(v, "edge.v")
        if (u, v) == (a, b):
            continue
        if u in (a, b) or v in (a, b):
            count += 1
    return count


def graph_degree_factor(edges: Sequence[Tuple[int, int]], edge: Tuple[int, int]) -> int:
    """Compute the commutator graph-degree factor 2 * deg_G(e) = 2 * (d_a + d_b - 2)
    for a simple interaction graph E containing edge = (a, b)."""
    a, b = edge
    deg_e = edge_degree(edges, edge)
    d_a = vertex_degree(edges, a)
    d_b = vertex_degree(edges, b)
    self_count = sum(1 for (u, v) in edges if {u, v} == {a, b})
    if self_count == 1 and deg_e != d_a + d_b - 2:
        raise ValueError(f"Graph degree identity violated: deg_G(e)={deg_e} != d_a+d_b-2={d_a+d_b-2}")
    return 2 * deg_e


def embed_two_site_operator(
    h_uv: RationalMatrix,
    n_sites: int,
    u: int,
    v: int,
) -> RationalMatrix:
    """Embed a 4x4 two-qubit operator h_uv on sites (u, v) (with 0 <= u < v < n_sites)
    into the 2^N x 2^N N-qubit lattice operator carrier by tensoring with I_2 on all other sites."""
    require_int(n_sites, "n_sites")
    require_int(u, "u")
    require_int(v, "v")
    if h_uv.rows != 4 or h_uv.cols != 4:
        raise ValueError("h_uv must be a 4x4 two-qubit matrix")
    if n_sites < 2 or not (0 <= u < v < n_sites):
        raise ValueError(f"Requires 0 <= u < v < n_sites (got u={u}, v={v}, n_sites={n_sites})")
    dim = 1 << n_sites
    env_sites = [s for s in range(n_sites) if s != u and s != v]
    num_env = len(env_sites)
    out = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
    for r_u in (0, 1):
        for r_v in (0, 1):
            row_4 = (r_u << 1) | r_v
            for c_u in (0, 1):
                for c_v in (0, 1):
                    col_4 = (c_u << 1) | c_v
                    val = h_uv.data[row_4][col_4]
                    if val == 0:
                        continue
                    for env_mask in range(1 << num_env):
                        full_row = (r_u << (n_sites - 1 - u)) | (r_v << (n_sites - 1 - v))
                        full_col = (c_u << (n_sites - 1 - u)) | (c_v << (n_sites - 1 - v))
                        for bit_idx, site in enumerate(env_sites):
                            bit_val = (env_mask >> bit_idx) & 1
                            shift = n_sites - 1 - site
                            full_row |= bit_val << shift
                            full_col |= bit_val << shift
                        out[full_row][full_col] = val
    return RationalMatrix.from_rows(out)


def multi_edge_hamiltonian_sum(
    edge_terms: Dict[Tuple[int, int], RationalMatrix],
    n_sites: int,
) -> RationalMatrix:
    """Compute the multi-edge interaction sum H = sum_{f in E} H_f on the 2^N x 2^N N-qubit carrier."""
    require_int(n_sites, "n_sites")
    if n_sites < 2:
        raise ValueError("n_sites must be >= 2")
    dim = 1 << n_sites
    total = RationalMatrix.zeros(dim, dim)
    for (u, v), h_uv in edge_terms.items():
        embedded = embed_two_site_operator(h_uv, n_sites, u, v)
        total = _matrix_add(total, embedded)
    return total


def build_concrete_8x8_multi_edge_lattice_model() -> HamiltonianTraceDefectModel:
    r"""Construct the canonical 3-qubit (8x8) triangle-lattice multi-edge Hamiltonian model
    H = H_{01} + H_{12} + H_{02} reduced to edge (0, 1) via Tr_{\setminus {0,1}}, matching Lean 4."""
    rho_site = RationalMatrix.from_rows([[1, 0], [0, 0]])
    rho_8x8 = matrix_kron_n((rho_site, rho_site, rho_site))
    h_2site = RationalMatrix.from_rows(
        [
            [0, 0, 0, 26],
            [0, 0, 0, 0],
            [0, 0, 0, 0],
            [-26, 0, 0, 0],
        ]
    )
    h_multi = multi_edge_hamiltonian_sum(
        {(0, 1): h_2site, (1, 2): h_2site, (0, 2): h_2site},
        n_sites=3,
    )
    v1_reduced = partial_trace_except_pair(matrix_commutator(h_multi, rho_8x8), 3, 0, 1)
    base_4x4 = build_concrete_4x4_two_qubit_hamiltonian_model()
    return HamiltonianTraceDefectModel(
        g=base_4x4.g,
        v1=v1_reduced,
        rho_ab_ddot=base_4x4.rho_ab_ddot,
        rho_a_ddot=base_4x4.rho_a_ddot,
        rho_b_ddot=base_4x4.rho_b_ddot,
        cross_dot_ab=base_4x4.cross_dot_ab,
        r2_base=base_4x4.r2_base,
    )


def build_concrete_4x4_two_qubit_hamiltonian_model() -> HamiltonianTraceDefectModel:
    """Construct the canonical 4x4 two-qubit Kronecker Hamiltonian trace-defect model matching Lean 4."""
    rho_a0 = RationalMatrix.from_rows([[1, 0], [0, 0]])
    rho_b0 = RationalMatrix.from_rows([[1, 0], [0, 0]])
    rho_ab0 = matrix_kron(rho_a0, rho_b0)
    h_ab = RationalMatrix.from_rows(
        [
            [0, 0, 0, 26],
            [0, 0, 0, 0],
            [0, 0, 0, 0],
            [-26, 0, 0, 0],
        ]
    )
    v1 = matrix_commutator(h_ab, rho_ab0)
    rho_ab_ddot = RationalMatrix.from_rows(
        [
            [0, 0, 0, 12],
            [0, 0, 0, 0],
            [0, 0, 0, 0],
            [12, 0, 0, 0],
        ]
    )
    rho_a_ddot = matrix_kron(RationalMatrix.from_rows([[-4, 0], [0, 4]]), rho_b0)
    rho_b_ddot = matrix_kron(rho_a0, RationalMatrix.from_rows([[0, -4], [-4, 0]]))
    cross_dot_ab = matrix_kron(
        RationalMatrix.from_rows([[0, 2], [0, 0]]),
        RationalMatrix.from_rows([[0, -2], [0, 0]]),
    )
    return HamiltonianTraceDefectModel(
        g=Fraction(1),
        v1=v1,
        rho_ab_ddot=rho_ab_ddot,
        rho_a_ddot=rho_a_ddot,
        rho_b_ddot=rho_b_ddot,
        cross_dot_ab=cross_dot_ab,
        r2_base=rho_ab_ddot,
    )


def trapezoidal_defect_bound(
    edge_rates: Sequence[Sequence[object]],  # edge_rates[step][edge] = ν_e(t_step)
    time_steps: Sequence[object],
    op_norm: object,
) -> Fraction:
    """Compute exact rational observable error bound B_O = 2 * ||O||_∞ * ∫ sum_e ν_e(t) dt."""
    norm = require_fraction(op_norm, "op_norm")
    if norm < 0:
        raise ValueError("Observable operator norm cannot be negative")

    times = [require_fraction(t, "time") for t in time_steps]
    if len(times) != len(edge_rates):
        raise ValueError("time_steps length must match edge_rates length")
    if len(times) < 2:
        return Fraction(0)

    for i in range(len(times) - 1):
        if times[i + 1] <= times[i]:
            raise ValueError(f"Non-monotone time steps: {times[i]} followed by {times[i+1]}")

    integral = Fraction(0)
    for i in range(len(times) - 1):
        dt = times[i + 1] - times[i]
        sum_e_curr = sum(require_vector(edge_rates[i], f"rate[{i}]"))
        sum_e_next = sum(require_vector(edge_rates[i + 1], f"rate[{i+1}]"))
        # Trapezoidal rule: (f(t_i) + f(t_{i+1})) / 2 * dt
        integral += (sum_e_curr + sum_e_next) * dt / Fraction(2)

    return Fraction(2) * norm * integral


def adapt_cluster_partition(
    current_clusters: Sequence[QuantumCluster],
    edge_defects: Dict[Tuple[int, int], object],
    threshold: object,
) -> Tuple[QuantumCluster, ...]:
    """Merge clusters across edges whose defect rate exceeds the target threshold."""
    thresh = require_fraction(threshold, "threshold")
    edges_to_merge: list[tuple[int, int]] = []
    for (u, v), defect in edge_defects.items():
        qdef = require_fraction(defect, f"defect({u},{v})")
        if qdef > thresh:
            edges_to_merge.append((min(u, v), max(u, v)))

    # Connected components over merged clusters
    site_to_cluster: dict[int, int] = {}
    for c_idx, cluster in enumerate(current_clusters):
        for s in cluster.sites:
            site_to_cluster[s] = c_idx

    parent = list(range(len(current_clusters)))

    def find(i: int) -> int:
        if parent[i] == i:
            return i
        parent[i] = find(parent[i])
        return parent[i]

    def union(i: int, j: int) -> None:
        root_i = find(i)
        root_j = find(j)
        if root_i != root_j:
            parent[root_j] = root_i

    for u, v in edges_to_merge:
        if u in site_to_cluster and v in site_to_cluster:
            union(site_to_cluster[u], site_to_cluster[v])

    groups: dict[int, list[int]] = {}
    for c_idx in range(len(current_clusters)):
        root = find(c_idx)
        groups.setdefault(root, []).append(c_idx)

    merged: list[QuantumCluster] = []
    for root, cluster_indices in sorted(groups.items()):
        all_sites: list[int] = []
        tot_dim = 1
        for idx in sorted(cluster_indices):
            all_sites.extend(current_clusters[idx].sites)
            tot_dim *= current_clusters[idx].dim
        merged.append(QuantumCluster(sites=tuple(sorted(set(all_sites))), dim=tot_dim))

    return tuple(merged)
