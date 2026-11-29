"""Non-Abelian Dressing Field Method (DFM) and spanning-tree gauge controls.

Implements exact rational 2x2 matrix algebra over Q, the Borel subgroup
B_2(Q) = T |><| N, finite connected carrier graphs with BFS spanning trees,
LocalGreen/GlobalRed punctured-diamond classification, two-stage Borel
dressing with T_1 -> T_2 intertwiners, P_5 incidence-poset DGA Bianchi
identities (K = bA + A cup A, D_A K = 0), and the three-layer QM-207..211
residual import ledger.

Source provenance:
- atlas/archive/quantum_like_files/code/nonabelian_dfm_control.py (QM-213)
- atlas/archive/quantum_like_files/code/holonomy_bridge_control.py (QM-207..211)
- dag/derivations/24_dressing_field/ravera_dfm_dossier.md (TFQ-1137 OPEN)

AuthorityEffect: None.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Literal

from gr_l1.domain.result import DomainError, Err, Ok, Result

DiamondClassification = Literal["GaugeTrivial", "FlatNontrivial", "Curved"]

DIAMOND_EDGES: tuple[tuple[int, int], ...] = (
    (0, 1),
    (1, 2),
    (0, 2),
    (2, 3),
    (1, 3),
)
DEFAULT_DIAMOND_TREE_EDGES: tuple[int, ...] = (0, 2, 3)

POSET_P5_COVERS: tuple[tuple[int, int], ...] = (
    (0, 1),
    (0, 2),
    (1, 3),
    (2, 3),
    (3, 4),
)
_POSET_P5_LESS: dict[int, tuple[int, ...]] = {
    0: (1, 2, 3, 4),
    1: (3, 4),
    2: (3, 4),
    3: (4,),
    4: (),
}
_POSET_P5_SATURATED_PATHS: dict[tuple[int, int], tuple[tuple[int, ...], ...]] = {
    (0, 1): ((0, 1),),
    (0, 2): ((0, 2),),
    (1, 3): ((1, 3),),
    (2, 3): ((2, 3),),
    (3, 4): ((3, 4),),
    (0, 3): ((0, 1, 3), (0, 2, 3)),
    (1, 4): ((1, 3, 4),),
    (2, 4): ((2, 3, 4),),
    (0, 4): ((0, 1, 3, 4), (0, 2, 3, 4)),
}


def _is_forbidden_float_or_complex(value: object) -> bool:
    if isinstance(value, (float, complex)):
        return True
    cls_name = type(value).__name__.lower()
    return "float" in cls_name or "complex" in cls_name


def _coerce_exact_fraction(value: object, label: str = "scalar") -> Result[Fraction, DomainError]:
    if isinstance(value, bool):
        return Err(
            DomainError("INVALID_SCALAR", f"{label} forbids bool: {value!r}"),
            refusal=True,
        )
    if _is_forbidden_float_or_complex(value):
        return Err(
            DomainError("FLOAT_FORBIDDEN", f"{label} forbids float/complex: {value!r}"),
            refusal=True,
        )
    if type(value) is Fraction:
        return Ok(value)
    if isinstance(value, int):
        return Ok(Fraction(value, 1))
    return Err(
        DomainError(
            "INVALID_SCALAR",
            f"{label} expected int or Fraction, got {type(value).__name__}",
        ),
        refusal=True,
    )


def _coerce_exact_int(value: object, label: str = "integer") -> Result[int, DomainError]:
    if isinstance(value, bool):
        return Err(
            DomainError("INVALID_SCALAR", f"{label} forbids bool: {value!r}"),
            refusal=True,
        )
    if _is_forbidden_float_or_complex(value):
        return Err(
            DomainError("FLOAT_FORBIDDEN", f"{label} forbids float/complex: {value!r}"),
            refusal=True,
        )
    if type(value) is int or isinstance(value, int):
        return Ok(int(value))
    return Err(
        DomainError("INVALID_SCALAR", f"{label} expected int, got {type(value).__name__}"),
        refusal=True,
    )


def _coerce_int_index(
    value: object, bound: int, label: str = "index"
) -> Result[int, DomainError]:
    int_res = _coerce_exact_int(value, label=label)
    if isinstance(int_res, Err):
        return int_res
    idx = int_res.value
    if idx < 0 or idx >= bound:
        return Err(
            DomainError("INDEX_OUT_OF_BOUNDS", f"{label} {idx} out of range 0..{bound - 1}"),
            refusal=True,
        )
    return Ok(idx)


@dataclass(frozen=True, slots=True)
class Mat2Q:
    """Exact 2x2 matrix over Q."""

    entries: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]

    def __post_init__(self) -> None:
        if len(self.entries) != 2 or len(self.entries[0]) != 2 or len(self.entries[1]) != 2:
            raise ValueError("SHAPE_MISMATCH: Mat2Q requires 2x2 entries")
        for row in self.entries:
            for item in row:
                if type(item) is not Fraction:
                    if _is_forbidden_float_or_complex(item):
                        raise TypeError("FLOAT_FORBIDDEN: Mat2Q requires exact Fraction entries")
                    raise TypeError("INVALID_SCALAR: Mat2Q requires exact Fraction entries")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Mat2Q):
            return False
        return self.entries == other.entries

    def __hash__(self) -> int:
        return hash((Mat2Q, self.entries))

    @classmethod
    def identity(cls) -> Mat2Q:
        """Return the 2x2 identity matrix over Q."""
        one = Fraction(1, 1)
        zero = Fraction(0, 1)
        return cls(((one, zero), (zero, one)))

    @classmethod
    def zero(cls) -> Mat2Q:
        """Return the 2x2 zero matrix over Q."""
        zero = Fraction(0, 1)
        return cls(((zero, zero), (zero, zero)))

    @classmethod
    def try_new(
        cls, a00: object, a01: object, a10: object, a11: object
    ) -> Result[Mat2Q, DomainError]:
        """Construct an exact 2x2 rational matrix with scalar refusal checks."""
        vals: list[Fraction] = []
        for name, raw in (("a00", a00), ("a01", a01), ("a10", a10), ("a11", a11)):
            res = _coerce_exact_fraction(raw, label=name)
            if isinstance(res, Err):
                return res
            vals.append(res.value)
        return Ok(cls(((vals[0], vals[1]), (vals[2], vals[3]))))

    @classmethod
    def try_from_rows(cls, rows: Sequence[Sequence[object]]) -> Result[Mat2Q, DomainError]:
        """Construct Mat2Q from a 2x2 row sequence."""
        if len(rows) != 2 or len(rows[0]) != 2 or len(rows[1]) != 2:
            return Err(
                DomainError("SHAPE_MISMATCH", "Mat2Q requires a 2x2 sequence of rows"),
                refusal=True,
            )
        return cls.try_new(rows[0][0], rows[0][1], rows[1][0], rows[1][1])

    def add(self, other: Mat2Q) -> Mat2Q:
        """Exact 2x2 matrix sum."""
        a, b = self.entries, other.entries
        return Mat2Q(
            (
                (a[0][0] + b[0][0], a[0][1] + b[0][1]),
                (a[1][0] + b[1][0], a[1][1] + b[1][1]),
            )
        )

    def sub(self, other: Mat2Q) -> Mat2Q:
        """Exact 2x2 matrix difference."""
        a, b = self.entries, other.entries
        return Mat2Q(
            (
                (a[0][0] - b[0][0], a[0][1] - b[0][1]),
                (a[1][0] - b[1][0], a[1][1] - b[1][1]),
            )
        )

    def mul(self, other: Mat2Q) -> Mat2Q:
        """Exact 2x2 matrix product."""
        a, b = self.entries, other.entries
        return Mat2Q(
            (
                (
                    a[0][0] * b[0][0] + a[0][1] * b[1][0],
                    a[0][0] * b[0][1] + a[0][1] * b[1][1],
                ),
                (
                    a[1][0] * b[0][0] + a[1][1] * b[1][0],
                    a[1][0] * b[0][1] + a[1][1] * b[1][1],
                ),
            )
        )

    def det(self) -> Fraction:
        """Exact determinant."""
        a = self.entries
        return a[0][0] * a[1][1] - a[0][1] * a[1][0]

    def trace(self) -> Fraction:
        """Exact trace."""
        a = self.entries
        return a[0][0] + a[1][1]

    def try_inv(self) -> Result[Mat2Q, DomainError]:
        """Exact matrix inverse, refusing singular matrices."""
        d = self.det()
        if d == 0:
            return Err(
                DomainError("SINGULAR_MATRIX", "Cannot invert singular 2x2 matrix"),
                refusal=True,
            )
        a = self.entries
        return Ok(Mat2Q(((a[1][1] / d, -a[0][1] / d), (-a[1][0] / d, a[0][0] / d))))


@dataclass(frozen=True, slots=True)
class B2Matrix:
    """Invertible upper-triangular 2x2 matrix in B_2(Q) = T |><| N."""

    d1: Fraction
    b: Fraction
    d2: Fraction

    def __post_init__(self) -> None:
        for name, item in (("d1", self.d1), ("b", self.b), ("d2", self.d2)):
            if type(item) is not Fraction:
                if _is_forbidden_float_or_complex(item):
                    raise TypeError(f"FLOAT_FORBIDDEN: {name} must be exact Fraction")
                raise TypeError(f"INVALID_SCALAR: {name} must be exact Fraction")
        if self.d1 == 0 or self.d2 == 0:
            raise ValueError("SINGULAR_BOREL: diagonal entries of B_2(Q) must be non-zero")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, B2Matrix):
            return False
        return (self.d1, self.b, self.d2) == (other.d1, other.b, other.d2)

    def __hash__(self) -> int:
        return hash((B2Matrix, self.d1, self.b, self.d2))

    @classmethod
    def identity(cls) -> B2Matrix:
        """Return the identity matrix in B_2(Q)."""
        return cls(Fraction(1, 1), Fraction(0, 1), Fraction(1, 1))

    @classmethod
    def try_new(cls, d1: object, b: object, d2: object) -> Result[B2Matrix, DomainError]:
        """Construct a Borel matrix [[d1, b], [0, d2]] with exact scalar & invertibility checks."""
        d1_res = _coerce_exact_fraction(d1, label="d1")
        if isinstance(d1_res, Err):
            return d1_res
        b_res = _coerce_exact_fraction(b, label="b")
        if isinstance(b_res, Err):
            return b_res
        d2_res = _coerce_exact_fraction(d2, label="d2")
        if isinstance(d2_res, Err):
            return d2_res
        if d1_res.value == 0 or d2_res.value == 0:
            return Err(
                DomainError("SINGULAR_BOREL", "Borel diagonal entries must be non-zero"),
                refusal=True,
            )
        return Ok(cls(d1_res.value, b_res.value, d2_res.value))

    @classmethod
    def try_from_mat2(cls, mat: Mat2Q) -> Result[B2Matrix, DomainError]:
        """Convert an upper-triangular invertible Mat2Q into B2Matrix."""
        if mat.entries[1][0] != 0:
            return Err(
                DomainError(
                    "NOT_UPPER_TRIANGULAR",
                    f"Lower-left entry must be 0 for B_2(Q), got {mat.entries[1][0]}",
                ),
                refusal=True,
            )
        return cls.try_new(mat.entries[0][0], mat.entries[0][1], mat.entries[1][1])

    def to_mat2(self) -> Mat2Q:
        """Embed B2Matrix into Mat2Q."""
        return Mat2Q(((self.d1, self.b), (Fraction(0, 1), self.d2)))

    def torus_part(self) -> B2Matrix:
        """Project onto the diagonal quotient torus T = B/N."""
        return B2Matrix(self.d1, Fraction(0, 1), self.d2)

    def unipotent_part(self) -> B2Matrix:
        """Return right unipotent factor n = T^{-1} M in N satisfying T * n == self."""
        return B2Matrix(Fraction(1, 1), self.b / self.d1, Fraction(1, 1))

    def is_unipotent(self) -> bool:
        """Return True iff matrix lies in the normal unipotent subgroup N."""
        return self.d1 == 1 and self.d2 == 1

    def is_diagonal(self) -> bool:
        """Return True iff matrix lies in the diagonal torus subgroup T."""
        return self.b == 0

    def mul(self, other: B2Matrix) -> B2Matrix:
        """Exact Borel subgroup multiplication."""
        return B2Matrix(
            self.d1 * other.d1,
            self.d1 * other.b + self.b * other.d2,
            self.d2 * other.d2,
        )

    def inv(self) -> B2Matrix:
        """Exact Borel subgroup inverse."""
        return B2Matrix(
            Fraction(1, 1) / self.d1,
            -self.b / (self.d1 * self.d2),
            Fraction(1, 1) / self.d2,
        )


@dataclass(frozen=True, slots=True)
class FiniteCarrierGraph:
    """Finite connected undirected graph with fixed edge orientations and BFS spanning trees."""

    vertex_count: int
    edges: tuple[tuple[int, int], ...]

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, FiniteCarrierGraph):
            return False
        return (self.vertex_count, self.edges) == (other.vertex_count, other.edges)

    def __hash__(self) -> int:
        return hash((FiniteCarrierGraph, self.vertex_count, self.edges))

    @classmethod
    def try_create(
        cls,
        vertex_count: object,
        edges: Sequence[tuple[object, object]],
    ) -> Result[FiniteCarrierGraph, DomainError]:
        """Validate vertex count, distinct endpoints, no parallel edges, and connectivity."""
        v_res = _coerce_exact_int(vertex_count, label="vertex_count")
        if isinstance(v_res, Err):
            return v_res
        n_verts = v_res.value
        if n_verts < 1:
            return Err(
                DomainError("INVALID_DIMENSION", f"vertex_count must be >= 1, got {n_verts}"),
                refusal=True,
            )
        parsed_res = _parse_graph_edges(n_verts, edges)
        if isinstance(parsed_res, Err):
            return parsed_res
        graph = cls(vertex_count=n_verts, edges=parsed_res.value)
        if len(graph.spanning_tree(root=0)) != n_verts - 1:
            return Err(
                DomainError("DISCONNECTED_GRAPH", "Carrier graph must be connected"),
                refusal=True,
            )
        return Ok(graph)

    def spanning_tree(self, root: int = 0) -> tuple[int, ...]:
        """Return edge indices of the BFS spanning tree rooted at ``root``."""
        adjacency: dict[int, list[tuple[int, int]]] = {v: [] for v in range(self.vertex_count)}
        for idx, (u, v) in enumerate(self.edges):
            adjacency[u].append((v, idx))
            adjacency[v].append((u, idx))
        seen = {root}
        tree: list[int] = []
        queue: deque[int] = deque([root])
        while queue:
            cur = queue.popleft()
            for nxt, e_idx in adjacency[cur]:
                if nxt not in seen:
                    seen.add(nxt)
                    tree.append(e_idx)
                    queue.append(nxt)
        return tuple(tree)

    def validate_spanning_tree(
        self, tree_edges: Sequence[object]
    ) -> Result[tuple[int, ...], DomainError]:
        """Verify that ``tree_edges`` forms a spanning tree of this connected graph."""
        if len(tree_edges) != self.vertex_count - 1:
            return Err(
                DomainError(
                    "INVALID_SPANNING_TREE",
                    f"Expected {self.vertex_count - 1} tree edges, got {len(tree_edges)}",
                ),
                refusal=True,
            )
        parsed: list[int] = []
        seen_idx: set[int] = set()
        for raw_idx in tree_edges:
            idx_res = _coerce_int_index(raw_idx, len(self.edges), label="tree_edge")
            if isinstance(idx_res, Err):
                return idx_res
            idx = idx_res.value
            if idx in seen_idx:
                return Err(
                    DomainError("INVALID_SPANNING_TREE", f"Duplicate tree edge index {idx}"),
                    refusal=True,
                )
            seen_idx.add(idx)
            parsed.append(idx)
        if not _is_tree_spanning(self.vertex_count, self.edges, parsed):
            return Err(
                DomainError("INVALID_SPANNING_TREE", "Selected edges do not span all vertices"),
                refusal=True,
            )
        return Ok(tuple(parsed))

    def cotree_edges(self, tree_edges: Sequence[int] | None = None) -> tuple[int, ...]:
        """Return indices of edges outside the chosen spanning tree."""
        chosen = set(self.spanning_tree() if tree_edges is None else tree_edges)
        return tuple(i for i in range(len(self.edges)) if i not in chosen)

    def first_betti_number(self) -> int:
        """Return b_1 = |E| - |V| + 1."""
        return len(self.edges) - self.vertex_count + 1

    def edge_index(self, u: int, v: int) -> tuple[int, int]:
        """Return ``(edge_index, direction)`` where +1 is u->v and -1 is v->u."""
        for idx, (a, b) in enumerate(self.edges):
            if (a, b) == (u, v):
                return idx, 1
            if (a, b) == (v, u):
                return idx, -1
        raise ValueError(f"NO_SUCH_EDGE: no edge between {u} and {v}")

    def _tree_parents(
        self, tree_edges: Sequence[int] | None = None, root: int = 0
    ) -> dict[int, tuple[int, int]]:
        chosen = self.spanning_tree(root=root) if tree_edges is None else tuple(tree_edges)
        adjacency: dict[int, list[tuple[int, int]]] = {v: [] for v in range(self.vertex_count)}
        for idx in chosen:
            a, b = self.edges[idx]
            adjacency[a].append((b, idx))
            adjacency[b].append((a, idx))
        parents: dict[int, tuple[int, int]] = {}
        seen = {root}
        queue: deque[int] = deque([root])
        while queue:
            cur = queue.popleft()
            for nxt, e_idx in adjacency[cur]:
                if nxt not in seen:
                    seen.add(nxt)
                    parents[nxt] = (cur, e_idx)
                    queue.append(nxt)
        return parents

    def tree_path(
        self, u: int, v: int, tree_edges: Sequence[int] | None = None
    ) -> tuple[int, ...]:
        """Return unique tree vertex path from ``u`` to ``v``."""
        parents = self._tree_parents(tree_edges=tree_edges, root=0)
        up = _walk_to_root(u, parents)
        vp = _walk_to_root(v, parents)
        vp_set = set(vp)
        common = next(x for x in up if x in vp_set)
        head = up[: up.index(common) + 1]
        tail = vp[: vp.index(common)]
        return tuple(head + tail[::-1])

    def fundamental_cycle(
        self, cotree_edge: int, tree_edges: Sequence[int] | None = None
    ) -> tuple[int, ...]:
        """Return closed vertex walk: tree path from b to a followed by cotree edge a -> b."""
        a, b = self.edges[cotree_edge]
        return self.tree_path(b, a, tree_edges=tree_edges) + (b,)


def _parse_graph_edges(
    n_verts: int, edges: Sequence[tuple[object, object]]
) -> Result[tuple[tuple[int, int], ...], DomainError]:
    parsed: list[tuple[int, int]] = []
    seen_undirected: set[tuple[int, int]] = set()
    for idx, pair in enumerate(edges):
        if len(pair) != 2:
            return Err(
                DomainError("SHAPE_MISMATCH", f"Edge {idx} must be a 2-tuple"),
                refusal=True,
            )
        u_res = _coerce_int_index(pair[0], n_verts, label=f"edges[{idx}][0]")
        if isinstance(u_res, Err):
            return u_res
        v_res = _coerce_int_index(pair[1], n_verts, label=f"edges[{idx}][1]")
        if isinstance(v_res, Err):
            return v_res
        u, v = u_res.value, v_res.value
        if u == v:
            return Err(
                DomainError("SELF_LOOP", f"Self-loop ({u}, {v}) is forbidden"),
                refusal=True,
            )
        canon = (u, v) if u < v else (v, u)
        if canon in seen_undirected:
            return Err(
                DomainError("PARALLEL_EDGE", f"Parallel edge ({u}, {v}) is forbidden"),
                refusal=True,
            )
        seen_undirected.add(canon)
        parsed.append((u, v))
    return Ok(tuple(parsed))


def _is_tree_spanning(
    n_verts: int, edges: Sequence[tuple[int, int]], tree_edges: Sequence[int]
) -> bool:
    adjacency: dict[int, list[int]] = {v: [] for v in range(n_verts)}
    for idx in tree_edges:
        u, v = edges[idx]
        adjacency[u].append(v)
        adjacency[v].append(u)
    seen = {0}
    queue: deque[int] = deque([0])
    while queue:
        cur = queue.popleft()
        for nxt in adjacency[cur]:
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return len(seen) == n_verts


def _walk_to_root(node: int, parents: dict[int, tuple[int, int]]) -> list[int]:
    path = [node]
    cur = node
    while cur in parents:
        cur = parents[cur][0]
        path.append(cur)
    return path


@dataclass(frozen=True, slots=True)
class DiamondClassificationReport:
    """Punctured-diamond LocalGreen/GlobalRed classification report."""

    classification: DiamondClassification
    face_f0_holonomy: Mat2Q
    is_local_green: bool
    is_global_red: bool
    tree_edges: tuple[int, ...]
    residual_edges: tuple[Mat2Q, ...]
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DiamondClassificationReport):
            return False
        return (
            self.classification,
            self.face_f0_holonomy,
            self.is_local_green,
            self.is_global_red,
            self.tree_edges,
            self.residual_edges,
            self.authority_effect,
        ) == (
            other.classification,
            other.face_f0_holonomy,
            other.is_local_green,
            other.is_global_red,
            other.tree_edges,
            other.residual_edges,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class SpanningTreeGaugeResult:
    """Spanning-tree dressing and fundamental-cycle holonomy receipt."""

    tree_edges: tuple[int, ...]
    cotree_edges: tuple[int, ...]
    first_betti_number: int
    transports: tuple[Mat2Q, ...]
    vertex_dressing: tuple[Mat2Q, ...]
    residual_edges: tuple[Mat2Q, ...]
    tree_edges_trivial: bool
    fundamental_cycle_holonomies: tuple[Mat2Q, ...]
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SpanningTreeGaugeResult):
            return False
        return (
            self.tree_edges,
            self.cotree_edges,
            self.first_betti_number,
            self.transports,
            self.vertex_dressing,
            self.residual_edges,
            self.tree_edges_trivial,
            self.fundamental_cycle_holonomies,
            self.authority_effect,
        ) == (
            other.tree_edges,
            other.cotree_edges,
            other.first_betti_number,
            other.transports,
            other.vertex_dressing,
            other.residual_edges,
            other.tree_edges_trivial,
            other.fundamental_cycle_holonomies,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class TwoStageBorelDressingReport:
    """Two-stage hierarchical Borel B_2(Q) = T |><| N dressing verification report."""

    tree_edges: tuple[int, ...]
    u_n: tuple[B2Matrix, ...]
    u_t: tuple[B2Matrix, ...]
    full_dressing: tuple[B2Matrix, ...]
    stage1_edges: tuple[B2Matrix, ...]
    stage2_edges: tuple[B2Matrix, ...]
    full_residual: tuple[B2Matrix, ...]
    stage1_all_unipotent: bool
    stage1_tree_diagonal: bool
    stage1_preserves_quotient: bool
    stage2_all_diagonal: bool
    factorization_matches_full_dressing: bool
    stage2_matches_full_residual: bool
    intertwiner_c: tuple[B2Matrix, ...] | None = None
    alt_residual: tuple[B2Matrix, ...] | None = None
    intertwiner_exact: bool | None = None
    cycle_traces_dets_invariant: bool | None = None
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, TwoStageBorelDressingReport):
            return False
        return (
            self.tree_edges,
            self.u_n,
            self.u_t,
            self.full_dressing,
            self.stage1_edges,
            self.stage2_edges,
            self.full_residual,
            self.stage1_all_unipotent,
            self.stage1_tree_diagonal,
            self.stage1_preserves_quotient,
            self.stage2_all_diagonal,
            self.factorization_matches_full_dressing,
            self.stage2_matches_full_residual,
            self.intertwiner_c,
            self.alt_residual,
            self.intertwiner_exact,
            self.cycle_traces_dets_invariant,
            self.authority_effect,
        ) == (
            other.tree_edges,
            other.u_n,
            other.u_t,
            other.full_dressing,
            other.stage1_edges,
            other.stage2_edges,
            other.full_residual,
            other.stage1_all_unipotent,
            other.stage1_tree_diagonal,
            other.stage1_preserves_quotient,
            other.stage2_all_diagonal,
            other.factorization_matches_full_dressing,
            other.stage2_matches_full_residual,
            other.intertwiner_c,
            other.alt_residual,
            other.intertwiner_exact,
            other.cycle_traces_dets_invariant,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class P5DgaBianchiReport:
    """Incidence poset P_5 DGA curvature and Bianchi identity verification report."""

    curvature: tuple[tuple[tuple[int, ...], Mat2Q], ...]
    bianchi_residual: tuple[tuple[tuple[int, ...], Mat2Q], ...]
    b_squared_is_zero: bool
    curvature_is_zero: bool
    bianchi_is_zero: bool
    gauged_covariance_exact: bool | None = None
    gauged_bianchi_is_zero: bool | None = None
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, P5DgaBianchiReport):
            return False
        return (
            self.curvature,
            self.bianchi_residual,
            self.b_squared_is_zero,
            self.curvature_is_zero,
            self.bianchi_is_zero,
            self.gauged_covariance_exact,
            self.gauged_bianchi_is_zero,
            self.authority_effect,
        ) == (
            other.curvature,
            other.bianchi_residual,
            other.b_squared_is_zero,
            other.curvature_is_zero,
            other.bianchi_is_zero,
            other.gauged_covariance_exact,
            other.gauged_bianchi_is_zero,
            other.authority_effect,
        )

    def curvature_dict(self) -> dict[tuple[int, ...], Mat2Q]:
        """Return curvature mapping keyed by P_5 2-chains."""
        return dict(self.curvature)

    def bianchi_dict(self) -> dict[tuple[int, ...], Mat2Q]:
        """Return Bianchi residual mapping keyed by P_5 3-chains."""
        return dict(self.bianchi_residual)


@dataclass(frozen=True, slots=True)
class ResidualImportLedgerEntry:
    """Three-layer separation entry from the QM-207..211 holonomy bridge ledger."""

    import_id: str
    import_name: str
    finite_invariant: str
    finite_status: str
    completion_step: str
    completion_status: str
    residual_import: str
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ResidualImportLedgerEntry):
            return False
        return (
            self.import_id,
            self.import_name,
            self.finite_invariant,
            self.finite_status,
            self.completion_step,
            self.completion_status,
            self.residual_import,
            self.authority_effect,
        ) == (
            other.import_id,
            other.import_name,
            other.finite_invariant,
            other.finite_status,
            other.completion_step,
            other.completion_status,
            other.residual_import,
            other.authority_effect,
        )


def _coerce_mat2_list(
    edge_mats: Sequence[Mat2Q | B2Matrix], label: str = "edge_mats"
) -> Result[list[tuple[Mat2Q, Mat2Q]], DomainError]:
    pairs: list[tuple[Mat2Q, Mat2Q]] = []
    for idx, raw in enumerate(edge_mats):
        if isinstance(raw, B2Matrix):
            mat = raw.to_mat2()
            inv = raw.inv().to_mat2()
            pairs.append((mat, inv))
        elif isinstance(raw, Mat2Q):
            inv_res = raw.try_inv()
            if isinstance(inv_res, Err):
                return inv_res
            pairs.append((raw, inv_res.value))
        else:
            return Err(
                DomainError(
                    "INVALID_MATRIX",
                    f"{label}[{idx}] expected Mat2Q or B2Matrix, got {type(raw).__name__}",
                ),
                refusal=True,
            )
    return Ok(pairs)


def _walk_holonomy_steps(
    mat_pairs: Sequence[tuple[Mat2Q, Mat2Q]], steps: Sequence[tuple[int, int]]
) -> Mat2Q:
    acc = Mat2Q.identity()
    for e_idx, direction in steps:
        step_mat = mat_pairs[e_idx][0] if direction == 1 else mat_pairs[e_idx][1]
        acc = step_mat.mul(acc)
    return acc


def _closed_walk_steps(
    graph: FiniteCarrierGraph, walk: Sequence[int]
) -> tuple[tuple[int, int], ...]:
    return tuple(graph.edge_index(u, v) for u, v in zip(walk[:-1], walk[1:], strict=True))


def _gauge_transform_mat2(
    edges: Sequence[tuple[int, int]],
    mats: Sequence[Mat2Q],
    g: Sequence[Mat2Q],
    g_inv: Sequence[Mat2Q],
) -> tuple[Mat2Q, ...]:
    return tuple(
        g[t].mul(mat).mul(g_inv[s]) for (s, t), mat in zip(edges, mats, strict=True)
    )


def _bfs_tree_transport(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    mat_pairs: Sequence[tuple[Mat2Q, Mat2Q]],
    tree_edges: Sequence[int],
    root: int,
) -> list[Mat2Q]:
    adj: list[list[tuple[int, int, int]]] = [[] for _ in range(n_verts)]
    for e_idx in tree_edges:
        s, t = edges[e_idx]
        adj[s].append((t, e_idx, 1))
        adj[t].append((s, e_idx, -1))
    transport: list[Mat2Q] = [Mat2Q.identity() for _ in range(n_verts)]
    visited = [False] * n_verts
    visited[root] = True
    queue: deque[int] = deque([root])
    while queue:
        u = queue.popleft()
        for v, e_idx, direction in adj[u]:
            if not visited[v]:
                visited[v] = True
                step_mat = mat_pairs[e_idx][0] if direction == 1 else mat_pairs[e_idx][1]
                transport[v] = step_mat.mul(transport[u])
                queue.append(v)
    return transport


def spanning_tree_gauge_fix(
    vertex_count: int,
    edges: Sequence[tuple[int, int]],
    edge_mats: Sequence[Mat2Q | B2Matrix],
    tree_edges: Sequence[int] | None = None,
    root: int = 0,
) -> Result[SpanningTreeGaugeResult, DomainError]:
    """Perform spanning-tree gauge fixing on a connected carrier graph over GL(2, Q)."""
    graph_res = FiniteCarrierGraph.try_create(vertex_count, edges)
    if isinstance(graph_res, Err):
        return graph_res
    graph = graph_res.value
    root_res = _coerce_int_index(root, graph.vertex_count, label="root")
    if isinstance(root_res, Err):
        return root_res
    root_idx = root_res.value
    if len(edge_mats) != len(graph.edges):
        return Err(
            DomainError(
                "SHAPE_MISMATCH",
                f"edge_mats length {len(edge_mats)} != edges length {len(graph.edges)}",
            ),
            refusal=True,
        )
    mats_res = _coerce_mat2_list(edge_mats)
    if isinstance(mats_res, Err):
        return mats_res
    mat_pairs = mats_res.value
    chosen_res = (
        Ok(graph.spanning_tree(root=root_idx))
        if tree_edges is None
        else graph.validate_spanning_tree(tree_edges)
    )
    if isinstance(chosen_res, Err):
        return chosen_res
    chosen_tree = chosen_res.value
    transports = _bfs_tree_transport(
        graph.vertex_count, graph.edges, mat_pairs, chosen_tree, root_idx
    )
    dressing = [t.try_inv() for t in transports]
    vertex_dressing: list[Mat2Q] = []
    for d_res in dressing:
        if isinstance(d_res, Err):
            return d_res
        vertex_dressing.append(d_res.value)
    raw_mats = [pair[0] for pair in mat_pairs]
    residual = _gauge_transform_mat2(graph.edges, raw_mats, vertex_dressing, transports)
    res_pairs = [(m, m.try_inv()) for m in residual]
    inv_pairs: list[tuple[Mat2Q, Mat2Q]] = []
    for m, m_inv_res in res_pairs:
        if isinstance(m_inv_res, Err):
            return m_inv_res
        inv_pairs.append((m, m_inv_res.value))
    cotree = graph.cotree_edges(chosen_tree)
    cycle_hols = tuple(
        _walk_holonomy_steps(
            inv_pairs, _closed_walk_steps(graph, graph.fundamental_cycle(c_idx, chosen_tree))
        )
        for c_idx in cotree
    )
    ident = Mat2Q.identity()
    return Ok(
        SpanningTreeGaugeResult(
            tree_edges=chosen_tree,
            cotree_edges=cotree,
            first_betti_number=graph.first_betti_number(),
            transports=tuple(transports),
            vertex_dressing=tuple(vertex_dressing),
            residual_edges=residual,
            tree_edges_trivial=all(residual[i] == ident for i in chosen_tree),
            fundamental_cycle_holonomies=cycle_hols,
        )
    )


def classify_diamond_connection(
    edge_mats: Sequence[Mat2Q | B2Matrix],
    tree_edges: Sequence[int] = DEFAULT_DIAMOND_TREE_EDGES,
) -> Result[DiamondClassificationReport, DomainError]:
    """Classify a punctured-diamond connection into GaugeTrivial, FlatNontrivial, or Curved."""
    if len(edge_mats) != len(DIAMOND_EDGES):
        return Err(
            DomainError(
                "SHAPE_MISMATCH",
                f"Punctured diamond requires {len(DIAMOND_EDGES)} edges, got {len(edge_mats)}",
            ),
            refusal=True,
        )
    mats_res = _coerce_mat2_list(edge_mats)
    if isinstance(mats_res, Err):
        return mats_res
    gauge_res = spanning_tree_gauge_fix(4, DIAMOND_EDGES, edge_mats, tree_edges=tree_edges, root=0)
    if isinstance(gauge_res, Err):
        return gauge_res
    gauge = gauge_res.value
    face_f0 = _walk_holonomy_steps(mats_res.value, ((0, 1), (1, 1), (2, -1)))
    ident = Mat2Q.identity()
    if face_f0 != ident:
        classification: DiamondClassification = "Curved"
        local_green = False
        global_red = False
    elif all(m == ident for m in gauge.residual_edges):
        classification = "GaugeTrivial"
        local_green = True
        global_red = False
    else:
        classification = "FlatNontrivial"
        local_green = True
        global_red = True
    return Ok(
        DiamondClassificationReport(
            classification=classification,
            face_f0_holonomy=face_f0,
            is_local_green=local_green,
            is_global_red=global_red,
            tree_edges=gauge.tree_edges,
            residual_edges=gauge.residual_edges,
        )
    )


def _coerce_borel_list(
    edge_mats: Sequence[B2Matrix], expected_len: int, label: str = "edge_mats"
) -> Result[list[B2Matrix], DomainError]:
    if len(edge_mats) != expected_len:
        return Err(
            DomainError(
                "SHAPE_MISMATCH",
                f"{label} expected length {expected_len}, got {len(edge_mats)}",
            ),
            refusal=True,
        )
    out: list[B2Matrix] = []
    for idx, item in enumerate(edge_mats):
        if not isinstance(item, B2Matrix):
            return Err(
                DomainError(
                    "INVALID_BOREL_MATRIX",
                    f"{label}[{idx}] must be B2Matrix, got {type(item).__name__}",
                ),
                refusal=True,
            )
        out.append(item)
    return Ok(out)


def _bfs_borel_tree_transport(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    edge_mats: Sequence[B2Matrix],
    tree_edges: Sequence[int],
    root: int,
) -> tuple[list[B2Matrix], list[B2Matrix], list[B2Matrix]]:
    adj: list[list[tuple[int, int, int]]] = [[] for _ in range(n_verts)]
    for e_idx in tree_edges:
        s, t = edges[e_idx]
        adj[s].append((t, e_idx, 1))
        adj[t].append((s, e_idx, -1))
    transport = [B2Matrix.identity() for _ in range(n_verts)]
    visited = [False] * n_verts
    visited[root] = True
    queue: deque[int] = deque([root])
    while queue:
        u = queue.popleft()
        for v, e_idx, direction in adj[u]:
            if not visited[v]:
                visited[v] = True
                step = edge_mats[e_idx] if direction == 1 else edge_mats[e_idx].inv()
                transport[v] = step.mul(transport[u])
                queue.append(v)
    dressing = [t.inv() for t in transport]
    residual = _gauge_transform_borel(edges, edge_mats, dressing)
    return transport, dressing, residual


def _gauge_transform_borel(
    edges: Sequence[tuple[int, int]],
    edge_mats: Sequence[B2Matrix],
    vertex_gauge: Sequence[B2Matrix],
) -> list[B2Matrix]:
    g_inv = [g.inv() for g in vertex_gauge]
    return [
        vertex_gauge[t].mul(mat).mul(g_inv[s])
        for (s, t), mat in zip(edges, edge_mats, strict=True)
    ]


def _check_alt_tree_intertwiner(
    graph: FiniteCarrierGraph,
    borel_edges: Sequence[B2Matrix],
    primary_tree: Sequence[int],
    full_dressing: Sequence[B2Matrix],
    full_residual: Sequence[B2Matrix],
    alt_tree_edges: Sequence[int],
    root_idx: int,
) -> Result[tuple[tuple[B2Matrix, ...], tuple[B2Matrix, ...], bool, bool], DomainError]:
    alt_res = graph.validate_spanning_tree(alt_tree_edges)
    if isinstance(alt_res, Err):
        return alt_res
    alt_tree = alt_res.value
    _, alt_dressing, alt_residual = _bfs_borel_tree_transport(
        graph.vertex_count, graph.edges, borel_edges, alt_tree, root_idx
    )
    intertwiner = [g2.mul(g1.inv()) for g1, g2 in zip(full_dressing, alt_dressing, strict=True)]
    regauged = _gauge_transform_borel(graph.edges, full_residual, intertwiner)
    intertwiner_exact = regauged == alt_residual
    res1_pairs = [(m.to_mat2(), m.inv().to_mat2()) for m in full_residual]
    res2_pairs = [(m.to_mat2(), m.inv().to_mat2()) for m in alt_residual]
    invariant = True
    for c_idx in graph.cotree_edges(primary_tree):
        steps = _closed_walk_steps(graph, graph.fundamental_cycle(c_idx, primary_tree))
        hol1 = _walk_holonomy_steps(res1_pairs, steps)
        hol2 = _walk_holonomy_steps(res2_pairs, steps)
        if hol1.trace() != hol2.trace() or hol1.det() != hol2.det():
            invariant = False
            break
    return Ok((tuple(intertwiner), tuple(alt_residual), intertwiner_exact, invariant))


def two_stage_borel_dress(
    edge_mats: Sequence[B2Matrix],
    tree_edges: Sequence[int] = DEFAULT_DIAMOND_TREE_EDGES,
    alt_tree_edges: Sequence[int] | None = None,
    vertex_count: int = 4,
    edges: Sequence[tuple[int, int]] = DIAMOND_EDGES,
    root: int = 0,
) -> Result[TwoStageBorelDressingReport, DomainError]:
    """Run two-stage hierarchical Borel B_2(Q) = T |><| N dressing on a connected graph."""
    graph_res = FiniteCarrierGraph.try_create(vertex_count, edges)
    if isinstance(graph_res, Err):
        return graph_res
    graph = graph_res.value
    root_res = _coerce_int_index(root, graph.vertex_count, label="root")
    if isinstance(root_res, Err):
        return root_res
    root_idx = root_res.value
    borel_res = _coerce_borel_list(edge_mats, len(graph.edges))
    if isinstance(borel_res, Err):
        return borel_res
    borel_edges = borel_res.value
    tree_res = graph.validate_spanning_tree(tree_edges)
    if isinstance(tree_res, Err):
        return tree_res
    chosen_tree = tree_res.value

    t_borel, full_dressing, full_residual = _bfs_borel_tree_transport(
        graph.vertex_count, graph.edges, borel_edges, chosen_tree, root_idx
    )
    u_n: list[B2Matrix] = []
    u_t: list[B2Matrix] = []
    for t_v in t_borel:
        d_v = t_v.torus_part()
        n_v = t_v.unipotent_part()
        u_n.append(d_v.mul(n_v.inv()).mul(d_v.inv()))
        u_t.append(d_v.inv())

    stage1 = _gauge_transform_borel(graph.edges, borel_edges, u_n)
    stage2 = _gauge_transform_borel(graph.edges, stage1, u_t)

    intertwiner_c: tuple[B2Matrix, ...] | None = None
    alt_residual: tuple[B2Matrix, ...] | None = None
    intertwiner_exact: bool | None = None
    cycle_invariant: bool | None = None
    if alt_tree_edges is not None:
        alt_check = _check_alt_tree_intertwiner(
            graph, borel_edges, chosen_tree, full_dressing, full_residual, alt_tree_edges, root_idx
        )
        if isinstance(alt_check, Err):
            return alt_check
        intertwiner_c, alt_residual, intertwiner_exact, cycle_invariant = alt_check.value

    return Ok(
        TwoStageBorelDressingReport(
            tree_edges=chosen_tree,
            u_n=tuple(u_n),
            u_t=tuple(u_t),
            full_dressing=tuple(full_dressing),
            stage1_edges=tuple(stage1),
            stage2_edges=tuple(stage2),
            full_residual=tuple(full_residual),
            stage1_all_unipotent=all(m.is_unipotent() for m in u_n),
            stage1_tree_diagonal=all(stage1[i].is_diagonal() for i in chosen_tree),
            stage1_preserves_quotient=all(
                s1.torus_part() == orig.torus_part()
                for s1, orig in zip(stage1, borel_edges, strict=True)
            ),
            stage2_all_diagonal=all(m.is_diagonal() for m in u_t),
            factorization_matches_full_dressing=all(
                ut.mul(un) == fd for ut, un, fd in zip(u_t, u_n, full_dressing, strict=True)
            ),
            stage2_matches_full_residual=(stage2 == full_residual),
            intertwiner_c=intertwiner_c,
            alt_residual=alt_residual,
            intertwiner_exact=intertwiner_exact,
            cycle_traces_dets_invariant=cycle_invariant,
        )
    )


def poset_p5_chains(degree: int) -> tuple[tuple[int, ...], ...]:
    """Enumerate all strict chains [v_0 < ... < v_degree] in P_5 = {0 < {1,2} < 3 < 4}."""
    if isinstance(degree, bool) or not isinstance(degree, int) or degree < 0 or degree > 3:
        return ()
    results: list[tuple[int, ...]] = []

    def _backtrack(prefix: list[int]) -> None:
        if len(prefix) == degree + 1:
            results.append(tuple(prefix))
            return
        for nxt in _POSET_P5_LESS[prefix[-1]]:
            prefix.append(nxt)
            _backtrack(prefix)
            prefix.pop()

    for start in range(5):
        _backtrack([start])
    return tuple(results)


def flat_cover_extension_p5(
    covers: Mapping[tuple[int, int], Mat2Q | B2Matrix],
) -> Result[dict[tuple[int, int], Mat2Q] | dict[tuple[int, ...], Mat2Q], DomainError]:
    """Extend cover maps along saturated chains in P_5; refuse path-dependent covers."""
    cover_mats: dict[tuple[int, int], Mat2Q] = {}
    for edge in POSET_P5_COVERS:
        if edge not in covers:
            return Err(
                DomainError("MISSING_COVER_EDGE", f"Missing P_5 cover edge {edge}"),
                refusal=True,
            )
        raw = covers[edge]
        if isinstance(raw, B2Matrix):
            cover_mats[edge] = raw.to_mat2()
        elif isinstance(raw, Mat2Q):
            cover_mats[edge] = raw
        else:
            return Err(
                DomainError(
                    "INVALID_MATRIX",
                    f"Cover {edge} expected Mat2Q or B2Matrix, got {type(raw).__name__}",
                ),
                refusal=True,
            )

    cochain1: dict[tuple[int, ...], Mat2Q] = {}
    for pair in poset_p5_chains(1):
        u, v = pair
        paths = _POSET_P5_SATURATED_PATHS[(u, v)]
        first_prod = _saturated_path_product(cover_mats, paths[0])
        for other in paths[1:]:
            other_prod = _saturated_path_product(cover_mats, other)
            if other_prod != first_prod:
                return Err(
                    DomainError(
                        "PATH_DEPENDENT_COVER",
                        f"Saturated paths {paths[0]} and {other} disagree on ({u}, {v})",
                    ),
                    refusal=True,
                )
        cochain1[pair] = first_prod
    return Ok(cochain1)


def _saturated_path_product(
    cover_mats: Mapping[tuple[int, int], Mat2Q], path: tuple[int, ...]
) -> Mat2Q:
    acc = Mat2Q.identity()
    for idx in range(len(path) - 1):
        acc = acc.mul(cover_mats[(path[idx], path[idx + 1])])
    return acc


def _dga_internal_differential(
    degree: int, cochain: Mapping[tuple[int, ...], Mat2Q]
) -> dict[tuple[int, ...], Mat2Q]:
    out: dict[tuple[int, ...], Mat2Q] = {}
    for chain in poset_p5_chains(degree + 1):
        acc = Mat2Q.zero()
        for i in range(1, degree + 1):
            face = chain[:i] + chain[i + 1 :]
            acc = acc.add(cochain[face]) if i % 2 == 0 else acc.sub(cochain[face])
        out[chain] = acc
    return out


def _dga_cup(
    deg_f: int,
    f: Mapping[tuple[int, ...], Mat2Q],
    deg_g: int,
    g: Mapping[tuple[int, ...], Mat2Q],
) -> dict[tuple[int, ...], Mat2Q]:
    out: dict[tuple[int, ...], Mat2Q] = {}
    for chain in poset_p5_chains(deg_f + deg_g):
        out[chain] = f[chain[: deg_f + 1]].mul(g[chain[deg_f:]])
    return out


def _dga_curvature(a: Mapping[tuple[int, ...], Mat2Q]) -> dict[tuple[int, ...], Mat2Q]:
    ba = _dga_internal_differential(1, a)
    aa = _dga_cup(1, a, 1, a)
    return {ch: ba[ch].add(aa[ch]) for ch in poset_p5_chains(2)}


def _dga_bianchi(
    k: Mapping[tuple[int, ...], Mat2Q], a: Mapping[tuple[int, ...], Mat2Q]
) -> dict[tuple[int, ...], Mat2Q]:
    bk = _dga_internal_differential(2, k)
    ak = _dga_cup(1, a, 2, k)
    ka = _dga_cup(2, k, 1, a)
    return {ch: bk[ch].add(ak[ch]).sub(ka[ch]) for ch in poset_p5_chains(3)}


def _dga_gauge(
    f: Mapping[tuple[int, ...], Mat2Q],
    g: Sequence[Mat2Q],
    g_inv: Sequence[Mat2Q],
) -> dict[tuple[int, ...], Mat2Q]:
    return {ch: g[ch[0]].mul(mat).mul(g_inv[ch[-1]]) for ch, mat in f.items()}


def p5_dga_bianchi_residual(
    a_cochain: Mapping[tuple[int, ...], Mat2Q | B2Matrix],
    vertex_gauge: Sequence[Mat2Q | B2Matrix] | None = None,
) -> Result[P5DgaBianchiReport, DomainError]:
    """Compute P_5 incidence DGA curvature K = bA + A cup A and Bianchi D_A K."""
    chains1 = poset_p5_chains(1)
    a_mats: dict[tuple[int, ...], Mat2Q] = {}
    for ch in chains1:
        if ch not in a_cochain:
            return Err(
                DomainError("MISSING_CHAIN_COCHAIN", f"Missing 1-cochain value for chain {ch}"),
                refusal=True,
            )
        raw = a_cochain[ch]
        if isinstance(raw, B2Matrix):
            a_mats[ch] = raw.to_mat2()
        elif isinstance(raw, Mat2Q):
            a_mats[ch] = raw
        else:
            return Err(
                DomainError(
                    "INVALID_MATRIX",
                    f"1-cochain {ch} expected Mat2Q or B2Matrix, got {type(raw).__name__}",
                ),
                refusal=True,
            )

    b_a = _dga_internal_differential(1, a_mats)
    b2_a = _dga_internal_differential(2, b_a)
    k_curv = _dga_curvature(a_mats)
    bianchi = _dga_bianchi(k_curv, a_mats)
    zero = Mat2Q.zero()

    gauged_cov: bool | None = None
    gauged_bianchi: bool | None = None
    if vertex_gauge is not None:
        if len(vertex_gauge) != 5:
            return Err(
                DomainError(
                    "SHAPE_MISMATCH",
                    f"P_5 vertex_gauge requires 5 matrices, got {len(vertex_gauge)}",
                ),
                refusal=True,
            )
        g_res = _coerce_mat2_list(vertex_gauge, label="vertex_gauge")
        if isinstance(g_res, Err):
            return g_res
        g_mats = [pair[0] for pair in g_res.value]
        g_invs = [pair[1] for pair in g_res.value]
        a_u = _dga_gauge(a_mats, g_mats, g_invs)
        k_from_au = _dga_curvature(a_u)
        k_gauged = _dga_gauge(k_curv, g_mats, g_invs)
        bianchi_u = _dga_bianchi(k_from_au, a_u)
        gauged_cov = k_from_au == k_gauged
        gauged_bianchi = all(m == zero for m in bianchi_u.values())

    return Ok(
        P5DgaBianchiReport(
            curvature=tuple(sorted(k_curv.items())),
            bianchi_residual=tuple(sorted(bianchi.items())),
            b_squared_is_zero=all(m == zero for m in b2_a.values()),
            curvature_is_zero=all(m == zero for m in k_curv.values()),
            bianchi_is_zero=all(m == zero for m in bianchi.values()),
            gauged_covariance_exact=gauged_cov,
            gauged_bianchi_is_zero=gauged_bianchi,
        )
    )


def build_residual_import_ledger() -> tuple[ResidualImportLedgerEntry, ...]:
    """Return the 3-layer QM-207..211 holonomy bridge residual-import ledger."""
    return (
        ResidualImportLedgerEntry(
            import_id="QM-207",
            import_name="complex phase fiber U(1)",
            finite_invariant=(
                "cycle holonomies in mu_N on cotree edges: Hom(H_1(G), mu_N) = mu_N^{b_1}"
            ),
            finite_status="exactly computed (orbit census) and checked (tree gauge, factorization)",
            completion_step=(
                "Cauchy completion of (Q/Z, circle metric) to R/Z = U(1); mu_infty is dense"
            ),
            completion_status="imported: completeness of R",
            residual_import=(
                "existence of a nontrivial fiber group acting on amplitude labels; "
                "L1 weights are gauge invariant and cannot select it"
            ),
        ),
        ResidualImportLedgerEntry(
            import_id="QM-208",
            import_name="quadratic l2 readout",
            finite_invariant=(
                "I_2 = |sum c|^2 - sum |c|^2 != 0 and Sorkin I_3 = 0, exactly in Q(zeta_N)"
            ),
            finite_status="exactly computed; I_3 = 0 checked for the quadratic rule",
            completion_step=(
                "none for the rule; amplitudes sqrt(w) need an algebraic (not Cauchy) "
                "extension when w is not a square"
            ),
            completion_status="algebraic extension imported where used",
            residual_import=(
                "the composition rule add-then-square itself; I_3 = 0 characterizes it "
                "within a rule family but does not derive it"
            ),
        ),
        ResidualImportLedgerEntry(
            import_id="QM-209",
            import_name="noncommutative contexts",
            finite_invariant=(
                "central commutator holonomy X Z X^-1 Z^-1 = omega^-1 I in mu_d for "
                "the Weyl pair; = I for any diagonal pair"
            ),
            finite_status="exactly computed",
            completion_step=(
                "unitaries with entries in Q(zeta_N) over all N are dense in U(d); "
                "limits give general U(d)"
            ),
            completion_status=(
                "imported: completeness of R; density is a standard fact, not re-checked here"
            ),
            residual_import="the existence of a second context at all; L1 has one diagonal",
        ),
        ResidualImportLedgerEntry(
            import_id="QM-210",
            import_name="Born pairing",
            finite_invariant=(
                "diagonal Born weights equal the L1 weights (identity); transported weights "
                "|U c|^2 sum to the same total; Peres-Mermin Z/2 parity holonomy = -1"
            ),
            finite_status=(
                "exactly computed; the diagonal identity is immediate from the lift definition"
            ),
            completion_step=(
                "Gleason uniqueness of the quadratic frame function needs all frames "
                "in dimension >= 3"
            ),
            completion_status=(
                "imported: a continuum theorem, not reduced to finite cycles here"
            ),
            residual_import=(
                "noncontextuality of the frame function; finite KS/PM sets give "
                "obstructions, not uniqueness"
            ),
        ),
        ResidualImportLedgerEntry(
            import_id="QM-211",
            import_name="continuous unitary dynamics",
            finite_invariant=(
                "Z/m clocks with eigenphases in mu_m and half-step refinements squaring "
                "exactly to the coarse clock"
            ),
            finite_status="exactly computed",
            completion_step=(
                "for fixed initial order d, the half-step tower gives the subgroup "
                "union over k >= 0 of ((1/(d*2^k)) Z) / Z, a proper subgroup of Q/Z. "
                "It is dense in R/Z "
                "and completes to R/Z in the circle metric"
            ),
            completion_status="imported: completeness of R and strong continuity (Stone)",
            residual_import=(
                "continuity of t -> U(t) and the action unit; a finite clock fixes neither"
            ),
        ),
    )


__all__ = [
    "B2Matrix",
    "DEFAULT_DIAMOND_TREE_EDGES",
    "DIAMOND_EDGES",
    "DiamondClassification",
    "DiamondClassificationReport",
    "FiniteCarrierGraph",
    "Mat2Q",
    "P5DgaBianchiReport",
    "POSET_P5_COVERS",
    "ResidualImportLedgerEntry",
    "SpanningTreeGaugeResult",
    "TwoStageBorelDressingReport",
    "build_residual_import_ledger",
    "classify_diamond_connection",
    "flat_cover_extension_p5",
    "p5_dga_bianchi_residual",
    "poset_p5_chains",
    "spanning_tree_gauge_fix",
    "two_stage_borel_dress",
]
