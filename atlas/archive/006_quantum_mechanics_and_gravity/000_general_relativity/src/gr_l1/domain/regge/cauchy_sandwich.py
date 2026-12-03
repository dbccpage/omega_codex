"""Time-foliated 3+1 Cauchy sandwich simplicial triangulations with lapse/shift variations.

Supports both coordinate-free intrinsic squared-interval Cauchy sandwiches (over exact
``Fraction`` scalars and Cayley-Menger / Sylvester inertia validation) and the legacy
coordinate-backed representation.

AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Mapping, Sequence, Tuple, cast

import numpy as np

from gr_l1.domain.regge.lorentzian_regge import (
    IntrinsicLorentzian4Complex,
    Lorentzian4Complex,
    _is_plain_int,
    _normalize_edge_squares,
    canonical_edge,
    classify_simplex_signature,
    coerce_exact_interval,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result


def _validate_spatial_tetrahedra(
    spatial_tetrahedra: Sequence[Sequence[int]],
) -> Result[tuple[list[tuple[int, int, int, int]], set[int]], DomainError]:
    if not isinstance(spatial_tetrahedra, (tuple, list)):
        return Err(
            DomainError("INVALID_SPATIAL_TETRAHEDRA", "spatial_tetrahedra must be a tuple or list"),
            refusal=True,
        )
    tets: list[tuple[int, int, int, int]] = []
    base_verts: set[int] = set()
    for raw_tet in spatial_tetrahedra:
        if (
            not isinstance(raw_tet, (tuple, list))
            or len(raw_tet) != 4
            or not all(_is_plain_int(v) for v in raw_tet)
        ):
            return Err(
                DomainError("INVALID_SPATIAL_TETRAHEDRON", f"Tetrahedron {raw_tet!r} invalid"),
                refusal=True,
            )
        sorted_tet = tuple(sorted(raw_tet))
        if len(set(sorted_tet)) != 4:
            return Err(
                DomainError(
                    "DEGENERATE_SPATIAL_TETRAHEDRON",
                    f"Tetrahedron {raw_tet!r} has duplicate vertices",
                ),
                refusal=True,
            )
        tet = cast(tuple[int, int, int, int], sorted_tet)
        tets.append(tet)
        base_verts.update(tet)
    if len(base_verts) < 4:
        return Err(
            DomainError(
                "INSUFFICIENT_SPATIAL_VERTICES",
                "Spatial slice must contain at least 4 vertices for a 3-simplex",
            ),
            refusal=True,
        )
    return Ok((tets, base_verts))


def _resolve_top_vertex_map(
    base_verts: set[int],
    top_vertex_map: Mapping[int, int] | None,
) -> Result[dict[int, int], DomainError]:
    sorted_verts = sorted(base_verts)
    if top_vertex_map is None:
        max_id = max(sorted_verts)
        return Ok({v: max_id + 1 + i for i, v in enumerate(sorted_verts)})
    if not isinstance(top_vertex_map, Mapping):
        return Err(
            DomainError("INVALID_TOP_VERTEX_MAP", "top_vertex_map must be a mapping"),
            refusal=True,
        )
    if not all(_is_plain_int(k) for k in top_vertex_map.keys()):
        return Err(
            DomainError("INVALID_VERTEX_KEY", "top_vertex_map keys must be plain ints"),
            refusal=True,
        )
    if set(top_vertex_map.keys()) != base_verts:
        return Err(
            DomainError("INVALID_TOP_VERTEX_MAP", "top_vertex_map keys must match base vertices"),
            refusal=True,
        )
    resolved: dict[int, int] = {}
    for k, v in top_vertex_map.items():
        if not _is_plain_int(v):
            return Err(
                DomainError("INVALID_TOP_VERTEX_MAP", f"Top vertex {v!r} must be int"),
                refusal=True,
            )
        resolved[k] = v
    top_vals = set(resolved.values())
    if len(top_vals) != len(base_verts) or not top_vals.isdisjoint(base_verts):
        return Err(
            DomainError(
                "INVALID_TOP_VERTEX_MAP",
                "top_vertex_map values must be bijective and disjoint from base vertices",
            ),
            refusal=True,
        )
    return Ok(resolved)


def _prism_four_simplices(
    spatial_tetrahedra: Sequence[tuple[int, int, int, int]],
    top_map: Mapping[int, int],
) -> list[tuple[int, int, int, int, int]]:
    four_simplices: list[tuple[int, int, int, int, int]] = []
    for a0, b0, c0, d0 in spatial_tetrahedra:
        a1 = top_map[a0]
        b1 = top_map[b0]
        c1 = top_map[c0]
        d1 = top_map[d0]
        raw_prisms = (
            (a0, b0, c0, d0, d1),
            (a0, b0, c0, c1, d1),
            (a0, b0, b1, c1, d1),
            (a0, a1, b1, c1, d1),
        )
        for prism in raw_prisms:
            four_simplices.append(cast(tuple[int, int, int, int, int], tuple(sorted(prism))))
    return four_simplices


def _coerce_vertex_scalars(
    base_verts: set[int],
    mapping: Mapping[int, int | Fraction] | None,
    default: Fraction,
    label: str,
) -> Result[dict[int, Fraction], DomainError]:
    if mapping is not None and not isinstance(mapping, Mapping):
        return Err(
            DomainError("INVALID_VERTEX_MAPPING", f"{label} must be a mapping"),
            refusal=True,
        )
    result: dict[int, Fraction] = {v: default for v in base_verts}
    if mapping is None:
        return Ok(result)
    for k, raw in mapping.items():
        if not _is_plain_int(k):
            return Err(
                DomainError("INVALID_VERTEX_KEY", f"{label} key {k!r} must be an int"),
                refusal=True,
            )
        if k not in base_verts:
            return Err(
                DomainError("UNKNOWN_VERTEX", f"{label} key {k} not in spatial vertices"),
                refusal=True,
            )
        coerced = coerce_exact_interval(raw, f"{label}[{k}]")
        if isinstance(coerced, Err):
            return coerced
        result[k] = coerced.value
    return Ok(result)


def _coerce_pair_dots(
    base_verts: set[int],
    mapping: Mapping[tuple[int, int], int | Fraction] | None,
    label: str,
    *,
    symmetric: bool = False,
) -> Result[dict[tuple[int, int], Fraction], DomainError]:
    if mapping is None:
        return Ok({})
    if not isinstance(mapping, Mapping):
        return Err(
            DomainError("INVALID_PAIR_MAPPING", f"{label} must be a mapping"),
            refusal=True,
        )
    out: dict[tuple[int, int], Fraction] = {}
    for pair, raw in mapping.items():
        if (
            not isinstance(pair, (tuple, list))
            or len(pair) != 2
            or not _is_plain_int(pair[0])
            or not _is_plain_int(pair[1])
        ):
            return Err(
                DomainError("INVALID_PAIR_KEY", f"{label} key {pair!r} invalid"),
                refusal=True,
            )
        u, v = pair[0], pair[1]
        if u not in base_verts or v not in base_verts:
            return Err(
                DomainError(
                    "UNKNOWN_VERTEX",
                    f"{label} pair {(u, v)} references unknown spatial vertex",
                ),
                refusal=True,
            )
        if u == v:
            return Err(
                DomainError("SELF_PAIR_DOT", f"{label} self-pair {(u, v)} is not allowed"),
                refusal=True,
            )
        coerced = coerce_exact_interval(raw, f"{label}[{pair!r}]")
        if isinstance(coerced, Err):
            return coerced
        if symmetric and (v, u) in out and out[(v, u)] != coerced.value:
            return Err(
                DomainError(
                    "ASYMMETRIC_SHIFT_PAIR_DOTS",
                    f"Conflicting {label} values for {(u, v)} and {(v, u)}",
                ),
                refusal=True,
            )
        out[(u, v)] = coerced.value
    return Ok(out)


def _symmetric_pair_dot(
    pair_dots: Mapping[tuple[int, int], Fraction],
    u: int,
    v: int,
) -> Fraction:
    if (u, v) in pair_dots:
        return pair_dots[(u, v)]
    if (v, u) in pair_dots:
        return pair_dots[(v, u)]
    return Fraction(0)


def _validate_foliation_tracks(
    base_verts: set[int],
    dt_val: Fraction,
    lapse_map: Mapping[int, Fraction],
    shift_map: Mapping[int, Fraction],
) -> Result[None, DomainError]:
    if dt_val <= 0:
        return Err(
            DomainError("NON_TIMELIKE_TRACK", f"Time step dt={dt_val} must be > 0"),
            refusal=True,
        )
    for v in sorted(base_verts):
        n_v = lapse_map[v]
        if n_v <= 0:
            return Err(
                DomainError("NON_TIMELIKE_TRACK", f"Lapse at vertex {v} must be > 0, got {n_v}"),
                refusal=True,
            )
        if shift_map[v] < 0 or shift_map[v] >= n_v * n_v:
            return Err(
                DomainError(
                    "NON_TIMELIKE_TRACK",
                    f"Non-timelike track at vertex {v}: shift_sq out of [0, lapse^2)",
                ),
                refusal=True,
            )
    return Ok(None)


def _validate_slice_tets(
    tets: Sequence[tuple[int, int, int, int]],
    edges: Mapping[tuple[int, int], Fraction],
) -> Result[None, DomainError]:
    for tau in tets:
        for u, w in itertools.combinations(tau, 2):
            ce = canonical_edge(u, w)
            if ce not in edges or edges[ce] <= 0:
                return Err(
                    DomainError(
                        "NON_SPACELIKE_SLICE",
                        f"Slice edge {ce} is missing or not strictly spacelike",
                    ),
                    refusal=True,
                )
        sig_res = classify_simplex_signature(edges, tau)
        if isinstance(sig_res, Err):
            return sig_res
        if not sig_res.value.is_spacelike_3d:
            return Err(
                DomainError(
                    "NON_SPACELIKE_SLICE",
                    f"Slice {tau} has inertia {sig_res.value.inertia}, expected (0,3,0)",
                ),
                refusal=True,
            )
    return Ok(None)


def _extrude_foliation_edges(
    base_verts: set[int],
    top_map: Mapping[int, int],
    sp_edges: Mapping[tuple[int, int], Fraction],
    dt_val: Fraction,
    lapse_map: Mapping[int, Fraction],
    shift_map: Mapping[int, Fraction],
    cross_map: Mapping[tuple[int, int], Fraction],
    pair_map: Mapping[tuple[int, int], Fraction],
) -> dict[tuple[int, int], Fraction]:
    full_edges: dict[tuple[int, int], Fraction] = dict(sp_edges)
    dt2 = dt_val * dt_val
    for v in base_verts:
        n_v = lapse_map[v]
        full_edges[canonical_edge(v, top_map[v])] = dt2 * (shift_map[v] - n_v * n_v)
    for u, v in itertools.combinations(sorted(base_verts), 2):
        ce_uv = canonical_edge(u, v)
        if ce_uv not in sp_edges:
            continue
        s_uv = sp_edges[ce_uv]
        n_u, n_v = lapse_map[u], lapse_map[v]
        b2_u, b2_v = shift_map[u], shift_map[v]
        d_uv = cross_map.get((u, v), Fraction(0))
        d_vu = cross_map.get((v, u), Fraction(0))
        b_uv = _symmetric_pair_dot(pair_map, u, v)
        u1, v1 = top_map[u], top_map[v]
        full_edges[canonical_edge(u, v1)] = (
            s_uv - dt2 * n_v * n_v - 2 * dt_val * d_vu + dt2 * b2_v
        )
        full_edges[canonical_edge(v, u1)] = (
            s_uv - dt2 * n_u * n_u - 2 * dt_val * d_uv + dt2 * b2_u
        )
        full_edges[canonical_edge(u1, v1)] = (
            s_uv
            - dt2 * (n_v - n_u) * (n_v - n_u)
            - 2 * dt_val * (d_uv + d_vu)
            + dt2 * (b2_u + b2_v - 2 * b_uv)
        )
    return full_edges


@dataclass
class IntrinsicCauchySandwich4Complex:
    """Coordinate-free 3+1 Cauchy sandwich complex over exact Fraction edge squares."""

    spatial_tetrahedra: List[Tuple[int, int, int, int]]
    edge_squares: Dict[Tuple[int, int], Fraction]
    top_vertex_map: Dict[int, int]
    lorentzian_complex: IntrinsicLorentzian4Complex
    dt: Fraction | None = None
    lapse: Dict[int, Fraction] | None = None
    validate_signature: bool = True

    @classmethod
    def from_edge_squares(
        cls,
        spatial_tetrahedra: Sequence[Sequence[int]],
        edge_squares: Mapping[tuple[int, int], int | Fraction],
        *,
        top_vertex_map: Mapping[int, int] | None = None,
        validate_signature: bool = True,
    ) -> Result[IntrinsicCauchySandwich4Complex, DomainError]:
        """Construct an intrinsic 3+1 Cauchy sandwich from signed squared intervals."""
        tet_res = _validate_spatial_tetrahedra(spatial_tetrahedra)
        if isinstance(tet_res, Err):
            return tet_res
        tets, base_verts = tet_res.value
        map_res = _resolve_top_vertex_map(base_verts, top_vertex_map)
        if isinstance(map_res, Err):
            return map_res
        top_map = map_res.value
        edge_res = _normalize_edge_squares(edge_squares)
        if isinstance(edge_res, Err):
            return edge_res
        norm_edges = edge_res.value
        four_simplices = _prism_four_simplices(tets, top_map)
        c4_res = IntrinsicLorentzian4Complex.from_edge_squares(
            norm_edges,
            four_simplices,
            validate_signature=validate_signature,
        )
        if isinstance(c4_res, Err):
            return c4_res
        return Ok(
            cls(
                spatial_tetrahedra=tets,
                edge_squares=dict(c4_res.value.edge_squares),
                top_vertex_map=top_map,
                lorentzian_complex=c4_res.value,
                dt=None,
                lapse=None,
                validate_signature=validate_signature,
            )
        )

    @classmethod
    def from_foliation_data(
        cls,
        spatial_tetrahedra: Sequence[Sequence[int]],
        spatial_edge_squares: Mapping[tuple[int, int], int | Fraction],
        *,
        dt: int | Fraction = Fraction(1),
        lapse: Mapping[int, int | Fraction] | None = None,
        shift_sq: Mapping[int, int | Fraction] | None = None,
        shift_cross_dots: Mapping[tuple[int, int], int | Fraction] | None = None,
        shift_pair_dots: Mapping[tuple[int, int], int | Fraction] | None = None,
        top_vertex_map: Mapping[int, int] | None = None,
        validate_signature: bool = True,
    ) -> Result[IntrinsicCauchySandwich4Complex, DomainError]:
        """Extrude intrinsic prism edge squares from spatial intervals, lapse, and shift."""
        tet_res = _validate_spatial_tetrahedra(spatial_tetrahedra)
        if isinstance(tet_res, Err):
            return tet_res
        tets, base_verts = tet_res.value
        map_res = _resolve_top_vertex_map(base_verts, top_vertex_map)
        if isinstance(map_res, Err):
            return map_res
        top_map = map_res.value
        dt_res = coerce_exact_interval(dt, "dt")
        sp_res = _normalize_edge_squares(spatial_edge_squares)
        lapse_res = _coerce_vertex_scalars(base_verts, lapse, Fraction(1), "lapse")
        shift_res = _coerce_vertex_scalars(base_verts, shift_sq, Fraction(0), "shift_sq")
        cross_res = _coerce_pair_dots(base_verts, shift_cross_dots, "shift_cross_dots")
        pair_res = _coerce_pair_dots(
            base_verts, shift_pair_dots, "shift_pair_dots", symmetric=True
        )
        for err_candidate in (dt_res, sp_res, lapse_res, shift_res, cross_res, pair_res):
            if isinstance(err_candidate, Err):
                return err_candidate
        dt_val = cast(Ok[Fraction], dt_res).value
        sp_edges = cast(Ok[dict[tuple[int, int], Fraction]], sp_res).value
        lapse_map = cast(Ok[dict[int, Fraction]], lapse_res).value
        shift_map = cast(Ok[dict[int, Fraction]], shift_res).value
        cross_map = cast(Ok[dict[tuple[int, int], Fraction]], cross_res).value
        pair_map = cast(Ok[dict[tuple[int, int], Fraction]], pair_res).value
        if validate_signature:
            for pre_res in (
                _validate_foliation_tracks(base_verts, dt_val, lapse_map, shift_map),
                _validate_slice_tets(tets, sp_edges),
            ):
                if isinstance(pre_res, Err):
                    return pre_res

        full_edges = _extrude_foliation_edges(
            base_verts,
            top_map,
            sp_edges,
            dt_val,
            lapse_map,
            shift_map,
            cross_map,
            pair_map,
        )
        res = cls.from_edge_squares(
            tets,
            full_edges,
            top_vertex_map=top_map,
            validate_signature=validate_signature,
        )
        if isinstance(res, Err):
            return res
        inst = res.value
        if validate_signature and not inst.is_spacelike_slice(1):
            return Err(
                DomainError("NON_SPACELIKE_SLICE", "Extruded top slice is not spacelike (0,3,0)"),
                refusal=True,
            )
        return Ok(
            cls(
                spatial_tetrahedra=inst.spatial_tetrahedra,
                edge_squares=inst.edge_squares,
                top_vertex_map=inst.top_vertex_map,
                lorentzian_complex=inst.lorentzian_complex,
                dt=dt_val,
                lapse=lapse_map,
                validate_signature=validate_signature,
            )
        )

    @property
    def num_vertices(self) -> int:
        return self.lorentzian_complex.num_vertices

    @property
    def num_edges(self) -> int:
        return self.lorentzian_complex.num_edges

    @property
    def num_triangles(self) -> int:
        return self.lorentzian_complex.num_triangles

    @property
    def num_tetrahedra(self) -> int:
        return self.lorentzian_complex.num_tetrahedra

    @property
    def num_four_simplices(self) -> int:
        return self.lorentzian_complex.num_four_simplices

    def euler_characteristic(self) -> int:
        """Compute Euler characteristic of the 4D sandwich complex."""
        return self.lorentzian_complex.euler_characteristic()

    def has_timelike_tracks(self) -> bool:
        """Check whether all vertical time-track edges are strictly timelike (s^2 < 0)."""
        for v, v_top in self.top_vertex_map.items():
            if not self.lorentzian_complex.is_timelike((v, v_top)):
                return False
        return True

    def is_spacelike_slice(self, slice_idx: int = 1) -> bool:
        """Check spacelike edges and (0, 3, 0) Sylvester inertia on slice tetrahedra."""
        for tau in self.spatial_tetrahedra:
            verts = [v if slice_idx == 0 else self.top_vertex_map[v] for v in tau]
            for u, w in itertools.combinations(verts, 2):
                if not self.lorentzian_complex.is_spacelike((u, w)):
                    return False
            sig_res = classify_simplex_signature(self.edge_squares, verts)
            if isinstance(sig_res, Err) or not sig_res.value.is_spacelike_3d:
                return False
        return True

    def is_cauchy_foliation(self) -> bool:
        """Verify timelike tracks, spacelike slices, and forward orientation when provided."""
        if self.dt is not None and self.dt <= 0:
            return False
        if self.lapse is not None:
            for v in self.top_vertex_map:
                if self.lapse.get(v, Fraction(1)) <= 0:
                    return False
        return (
            self.has_timelike_tracks()
            and self.is_spacelike_slice(0)
            and self.is_spacelike_slice(1)
        )

    def is_timelike_foliation(self) -> bool:
        """Return True iff all vertical tracks are strictly timelike."""
        return self.has_timelike_tracks()


@dataclass
class CauchySandwich4Complex:
    """4D simplicial Cauchy sandwich triangulation Sigma x [t_0, t_0 + Delta t]."""

    spatial_vertices: Dict[int, np.ndarray]
    spatial_tetrahedra: List[Tuple[int, ...]]
    t0: float = 0.0
    dt: float = 1.0
    lapse: Dict[int, float] = field(default_factory=dict)
    shift: Dict[int, np.ndarray] = field(default_factory=dict)
    tol: float = 1e-10

    lorentzian_complex: Lorentzian4Complex = field(init=False)
    _spatial_n: int = field(init=False)
    top_vertex_map: Dict[int, int] = field(init=False)
    _intrinsic: IntrinsicCauchySandwich4Complex | None = field(
        default=None, init=False, repr=False
    )

    def __post_init__(self) -> None:
        self._spatial_n = len(self.spatial_vertices)
        if self._spatial_n < 4:
            raise ValueError("Spatial slice must contain at least 4 vertices for a 3-simplex")

        for v in self.spatial_vertices:
            if v not in self.lapse:
                self.lapse[v] = 1.0
            if v not in self.shift:
                self.shift[v] = np.zeros(3, dtype=float)

        self.rebuild_sandwich()

    @classmethod
    def _from_intrinsic(
        cls,
        intrinsic: IntrinsicCauchySandwich4Complex,
    ) -> CauchySandwich4Complex:
        inst = cls.__new__(cls)
        inst.spatial_vertices = {}
        inst.spatial_tetrahedra = [tuple(t) for t in intrinsic.spatial_tetrahedra]
        inst.t0 = 0
        inst.dt = 1
        inst.lapse = {}
        inst.shift = {}
        inst.tol = 0
        inst.lorentzian_complex = Lorentzian4Complex._from_intrinsic(
            intrinsic.lorentzian_complex
        )
        inst._spatial_n = len(intrinsic.top_vertex_map)
        inst.top_vertex_map = dict(intrinsic.top_vertex_map)
        inst._intrinsic = intrinsic
        return inst

    @classmethod
    def from_edge_squares(
        cls,
        spatial_tetrahedra: Sequence[Sequence[int]],
        edge_squares: Mapping[tuple[int, int], int | Fraction],
        *,
        top_vertex_map: Mapping[int, int] | None = None,
        validate_signature: bool = True,
    ) -> Result[CauchySandwich4Complex, DomainError]:
        """Construct a coordinate-free CauchySandwich4Complex from exact signed edge squares."""
        return IntrinsicCauchySandwich4Complex.from_edge_squares(
            spatial_tetrahedra,
            edge_squares,
            top_vertex_map=top_vertex_map,
            validate_signature=validate_signature,
        ).map(cls._from_intrinsic)

    @classmethod
    def from_foliation_data(
        cls,
        spatial_tetrahedra: Sequence[Sequence[int]],
        spatial_edge_squares: Mapping[tuple[int, int], int | Fraction],
        *,
        dt: int | Fraction = Fraction(1),
        lapse: Mapping[int, int | Fraction] | None = None,
        shift_sq: Mapping[int, int | Fraction] | None = None,
        shift_cross_dots: Mapping[tuple[int, int], int | Fraction] | None = None,
        shift_pair_dots: Mapping[tuple[int, int], int | Fraction] | None = None,
        top_vertex_map: Mapping[int, int] | None = None,
        validate_signature: bool = True,
    ) -> Result[CauchySandwich4Complex, DomainError]:
        """Construct a coordinate-free CauchySandwich4Complex from foliation data."""
        return IntrinsicCauchySandwich4Complex.from_foliation_data(
            spatial_tetrahedra,
            spatial_edge_squares,
            dt=dt,
            lapse=lapse,
            shift_sq=shift_sq,
            shift_cross_dots=shift_cross_dots,
            shift_pair_dots=shift_pair_dots,
            top_vertex_map=top_vertex_map,
            validate_signature=validate_signature,
        ).map(cls._from_intrinsic)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CauchySandwich4Complex):
            return False
        if (self._intrinsic is None) != (other._intrinsic is None):
            return False
        if self._intrinsic is not None:
            return self._intrinsic == other._intrinsic
        if (
            self.spatial_tetrahedra != other.spatial_tetrahedra
            or self.t0 != other.t0
            or self.dt != other.dt
            or self.lapse != other.lapse
            or self.tol != other.tol
        ):
            return False
        if set(self.spatial_vertices.keys()) != set(other.spatial_vertices.keys()):
            return False
        if set(self.shift.keys()) != set(other.shift.keys()):
            return False
        return all(
            np.array_equal(self.spatial_vertices[k], other.spatial_vertices[k])
            for k in self.spatial_vertices
        ) and all(np.array_equal(self.shift[k], other.shift[k]) for k in self.shift)

    def rebuild_sandwich(self) -> None:
        """Construct 4D vertex coordinates and prism-triangulated 4-simplices."""
        if self._intrinsic is not None:
            return
        sorted_verts = sorted(self.spatial_vertices.keys())
        max_id = max(sorted_verts) if sorted_verts else 0
        self.top_vertex_map = {v: max_id + 1 + i for i, v in enumerate(sorted_verts)}
        v_coords_4d: Dict[int, np.ndarray] = {}

        for v, pos_3d in self.spatial_vertices.items():
            v_coords_4d[v] = np.array([self.t0, pos_3d[0], pos_3d[1], pos_3d[2]], dtype=float)
            n_v = self.lapse.get(v, 1.0)
            shift_v = self.shift.get(v, np.zeros(3, dtype=float))
            t1 = self.t0 + n_v * self.dt
            pos_final = pos_3d + shift_v * self.dt
            v_top = self.top_vertex_map[v]
            v_coords_4d[v_top] = np.array(
                [t1, pos_final[0], pos_final[1], pos_final[2]], dtype=float
            )

        four_simplices: List[Tuple[int, ...]] = []
        for tau in self.spatial_tetrahedra:
            a0, b0, c0, d0 = sorted(tau)
            a1 = self.top_vertex_map[a0]
            b1 = self.top_vertex_map[b0]
            c1 = self.top_vertex_map[c0]
            d1 = self.top_vertex_map[d0]
            four_simplices.extend(
                [
                    tuple(sorted((a0, b0, c0, d0, d1))),
                    tuple(sorted((a0, b0, c0, c1, d1))),
                    tuple(sorted((a0, b0, b1, c1, d1))),
                    tuple(sorted((a0, a1, b1, c1, d1))),
                ]
            )

        self.lorentzian_complex = Lorentzian4Complex(
            vertices=v_coords_4d,
            four_simplices=four_simplices,
            tol=self.tol,
        )

    @property
    def num_vertices(self) -> int:
        return self.lorentzian_complex.num_vertices

    @property
    def num_edges(self) -> int:
        return self.lorentzian_complex.num_edges

    @property
    def num_triangles(self) -> int:
        return self.lorentzian_complex.num_triangles

    @property
    def num_tetrahedra(self) -> int:
        return self.lorentzian_complex.num_tetrahedra

    @property
    def num_four_simplices(self) -> int:
        return self.lorentzian_complex.num_four_simplices

    def euler_characteristic(self) -> int:
        return self.lorentzian_complex.euler_characteristic()

    def coboundary_matrix(self, k: int) -> np.ndarray:
        return self.lorentzian_complex.coboundary_matrix(k)

    def boundary_matrix(self, k: int) -> np.ndarray:
        return self.lorentzian_complex.boundary_matrix(k)

    def has_timelike_tracks(self) -> bool:
        """Check whether vertical time-track edges are strictly timelike (s^2 < 0)."""
        if self._intrinsic is not None:
            return self._intrinsic.has_timelike_tracks()
        for v in self.spatial_vertices:
            v_top = self.top_vertex_map[v]
            edge = (min(v, v_top), max(v, v_top))
            if not self.lorentzian_complex.is_timelike(edge):
                return False
        return True

    def _tetrahedron_metric_is_spacelike(self, verts: List[int]) -> bool:
        """Check positive-definiteness of the induced 3D Minkowski Gram matrix on a tetrahedron."""
        coords = self.lorentzian_complex.vertices
        p0 = coords[verts[0]]
        eta = np.array([-1.0, 1.0, 1.0, 1.0], dtype=float)
        edge_vecs = [coords[v] - p0 for v in verts[1:]]
        gram = np.zeros((3, 3), dtype=float)
        for i in range(3):
            for j in range(i, 3):
                val = float(np.sum(eta * edge_vecs[i] * edge_vecs[j]))
                gram[i, j] = val
                gram[j, i] = val
        return float(np.min(np.linalg.eigvalsh(gram))) > self.tol

    def is_spacelike_slice(self, slice_idx: int = 1) -> bool:
        """Check spacelike edges and positive-definite induced 3-metric on slice tetrahedra."""
        if self._intrinsic is not None:
            return self._intrinsic.is_spacelike_slice(slice_idx)
        for tau in self.spatial_tetrahedra:
            verts = [v if slice_idx == 0 else self.top_vertex_map[v] for v in tau]
            for u, w in itertools.combinations(verts, 2):
                edge = (min(u, w), max(u, w))
                if not self.lorentzian_complex.is_spacelike(edge):
                    return False
            if not self._tetrahedron_metric_is_spacelike(verts):
                return False
        return True

    def is_cauchy_foliation(self) -> bool:
        """Verify timelike tracks, spacelike slices, and forward orientation."""
        if self._intrinsic is not None:
            return self._intrinsic.is_cauchy_foliation()
        if self.dt <= 0.0:
            return False
        for v in self.spatial_vertices:
            if self.lapse.get(v, 1.0) <= 0.0:
                return False
        return (
            self.has_timelike_tracks()
            and self.is_spacelike_slice(0)
            and self.is_spacelike_slice(1)
        )

    def is_timelike_foliation(self) -> bool:
        """Backward-compatible alias checking vertical tracks only."""
        if self._intrinsic is not None:
            return self._intrinsic.is_timelike_foliation()
        return self.has_timelike_tracks()

    def compute_gauge_1cochain_from_variation(
        self,
        delta_lapse: Dict[int, float],
        delta_shift: Dict[int, np.ndarray],
    ) -> np.ndarray:
        """Compute the 1-cochain beta in C^1 induced by lapse and shift variations."""
        if self._intrinsic is not None:
            raise NotImplementedError(
                "Coordinate-backed variation requires spatial_vertices; "
                "intrinsic edge-square sandwiches have empty spatial_vertices"
            )
        edges = self.lorentzian_complex.cells.get(1, [])
        beta = np.zeros(len(edges), dtype=float)

        delta_coords: Dict[int, np.ndarray] = {}
        for v in self.spatial_vertices:
            delta_coords[v] = np.zeros(4, dtype=float)
            v_top = self.top_vertex_map[v]
            dn = delta_lapse.get(v, 0.0)
            dsh = delta_shift.get(v, np.zeros(3, dtype=float))
            delta_coords[v_top] = self.dt * np.array(
                [dn, dsh[0], dsh[1], dsh[2]], dtype=float
            )

        eta = np.array([-1.0, 1.0, 1.0, 1.0])
        for idx, edge in enumerate(edges):
            u, w = edge
            edge_vec = (
                self.lorentzian_complex.vertices[w]
                - self.lorentzian_complex.vertices[u]
            )
            disp_diff = delta_coords[w] - delta_coords[u]
            beta[idx] = float(np.sum(eta * edge_vec * disp_diff))

        return beta

    def apply_lapse_shift_variation(
        self,
        delta_lapse: Dict[int, float],
        delta_shift: Dict[int, np.ndarray],
    ) -> Tuple[np.ndarray, np.ndarray]:
        """Apply lapse/shift variations and return algebraic coboundary (beta, d1 beta)."""
        if self._intrinsic is not None:
            raise NotImplementedError(
                "Coordinate-backed variation requires spatial_vertices; "
                "intrinsic edge-square sandwiches have empty spatial_vertices"
            )
        beta = self.compute_gauge_1cochain_from_variation(delta_lapse, delta_shift)
        d1 = self.coboundary_matrix(1)
        delta_omega = d1 @ beta
        return beta, delta_omega

    def build_sandwich_wdw_constraint_cochain(
        self,
        extrinsic_curvature_pert: float = 0.5,
    ) -> np.ndarray:
        """Injected test fixture assembling an artificial 2-cochain defect."""
        num_tri = self.num_triangles
        omega = np.zeros(num_tri, dtype=float)
        if num_tri > 0:
            omega[0] = extrinsic_curvature_pert
            if num_tri > 1:
                omega[num_tri // 2] = -0.5 * extrinsic_curvature_pert
        return omega


def build_canonical_3simplex_sandwich(
    dt: float = 1.0,
    lapse_val: float = 1.0,
    shift_val: float = 0.0,
) -> CauchySandwich4Complex:
    """Build a canonical Cauchy sandwich over a single regular spatial tetrahedron."""
    import math

    spatial_coords = {
        0: np.array([0.0, 0.0, 0.0]),
        1: np.array([1.0, 0.0, 0.0]),
        2: np.array([0.5, math.sqrt(3.0) / 2.0, 0.0]),
        3: np.array([0.5, math.sqrt(3.0) / 6.0, math.sqrt(2.0 / 3.0)]),
    }
    spatial_tetrahedra: List[Tuple[int, ...]] = [(0, 1, 2, 3)]
    lapse = {v: lapse_val for v in range(4)}
    shift = {v: np.array([shift_val, 0.0, 0.0]) for v in range(4)}
    return CauchySandwich4Complex(
        spatial_vertices=spatial_coords,
        spatial_tetrahedra=spatial_tetrahedra,
        dt=dt,
        lapse=lapse,
        shift=shift,
    )


__all__ = [
    "CauchySandwich4Complex",
    "IntrinsicCauchySandwich4Complex",
    "build_canonical_3simplex_sandwich",
]
