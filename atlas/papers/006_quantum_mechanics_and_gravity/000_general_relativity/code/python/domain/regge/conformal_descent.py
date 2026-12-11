"""Intrinsic conformal-ratio quotient, ExternalScaleTerms, and Kasner pinch descent.

Pure exact rational (`fractions.Fraction`) domain module with Railway-Oriented
Programming (`Result[T, DomainError]`), zero `float`, zero `math`, zero `assert`,
and `(-, +, +, +)` Lorentzian signature (`s_e < 0` timelike, `s_e == 0` null,
`s_e > 0` spacelike).

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from itertools import combinations

from gr_l1.domain.result import DomainError, Err, Ok, Result


class CausalCharacter(str, Enum):
    """Causal character of a signed squared interval under (-, +, +, +)."""

    TIMELIKE = "timelike"
    NULL = "null"
    SPACELIKE = "spacelike"


class ObservableKind(str, Enum):
    """Discrete gravitational observables partitioned by conformal descent status."""

    DIHEDRAL_BOOST_RATIO = "dihedral_boost_ratio"
    CAUSAL_CONE = "causal_cone"
    WEYL_ANISOTROPY_RATIO = "weyl_anisotropy_ratio"
    NULL_FOCUSING_SIGN = "null_focusing_sign"
    PROJECTIVE_EDGE_RATIO = "projective_edge_ratio"

    PROPER_LENGTH_SQ = "proper_length_sq"
    PROPER_AREA_SQ = "proper_area_sq"
    PROPER_VOLUME_SQ = "proper_volume_sq"
    KRETSCHMANN_SCALAR = "kretschmann_scalar"
    CLOCK_PROPER_TIME_SQ = "clock_proper_time_sq"
    MASS_SCALE_OBSERVABLE = "mass_scale_observable"
    PLANCK_ACTION_HBAR = "planck_action_hbar"
    NEWTON_GRAVITY_G = "newton_gravity_g"


def _gcd(a: int, b: int) -> int:
    x, y = abs(a), abs(b)
    while y:
        x, y = y, x % y
    return x


def _lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return abs(a * b) // _gcd(a, b)


def _parse_rational(value: object, label: str) -> Result[Fraction, DomainError]:
    if isinstance(value, bool):
        return Err(
            DomainError("BOOL_NOT_ALLOWED", f"{label} cannot be bool"),
            refusal=True,
        )
    if isinstance(value, float):
        return Err(
            DomainError("FLOAT_NOT_ALLOWED", f"{label} must be exact rational, not float"),
            refusal=True,
        )
    if isinstance(value, (int, Fraction)):
        return Ok(Fraction(value))
    if isinstance(value, str):
        try:
            return Ok(Fraction(value))
        except ValueError:
            return Err(
                DomainError("INVALID_RATIONAL", f"Invalid rational {label}: {value!r}"),
                refusal=True,
            )
    return Err(
        DomainError("INVALID_RATIONAL", f"Unsupported type for {label}: {type(value).__name__}"),
        refusal=True,
    )


def _parse_pos_rational(value: object, label: str, code: str) -> Result[Fraction, DomainError]:
    parsed = _parse_rational(value, label)
    if isinstance(parsed, Err):
        return parsed
    if parsed.value <= 0:
        return Err(
            DomainError(code, f"{label} must be > 0, got {parsed.value}"),
            refusal=True,
        )
    return parsed


def _parse_int_vertex(value: object, label: str) -> Result[int, DomainError]:
    if isinstance(value, bool) or not isinstance(value, int):
        return Err(
            DomainError("INVALID_VERTEX", f"{label} must be an integer, got {value!r}"),
            refusal=True,
        )
    return Ok(value)


def _canonical_edge(edge: object, label: str) -> Result[tuple[int, int], DomainError]:
    if not isinstance(edge, (tuple, list)) or len(edge) != 2:
        return Err(
            DomainError("INVALID_EDGE", f"{label} must be a 2-tuple of integers"),
            refusal=True,
        )
    u_res = _parse_int_vertex(edge[0], f"{label}[0]")
    if isinstance(u_res, Err):
        return u_res
    v_res = _parse_int_vertex(edge[1], f"{label}[1]")
    if isinstance(v_res, Err):
        return v_res
    u, v = u_res.value, v_res.value
    if u == v:
        return Err(
            DomainError("SELF_LOOP_EDGE", f"Self-loop edge ({u}, {v}) is not permitted"),
            refusal=True,
        )
    return Ok((u, v) if u < v else (v, u))


def _classify_causal(value: Fraction) -> CausalCharacter:
    if value < 0:
        return CausalCharacter.TIMELIKE
    if value == 0:
        return CausalCharacter.NULL
    return CausalCharacter.SPACELIKE


def _dedupe_strs(items: Sequence[str]) -> tuple[str, ...]:
    seen: set[str] = set()
    ordered: list[str] = []
    for item in items:
        if item not in seen:
            seen.add(item)
            ordered.append(item)
    return tuple(ordered)


@dataclass(frozen=True, slots=True)
class Terms:
    """Terms record listing shared conditions (`holds_on`) and provenance (`supplies_terms`)."""

    node_id: str
    holds_on: tuple[str, ...]
    supplies_terms: tuple[tuple[str, str], ...] = ()
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Terms):
            return False
        return (
            self.node_id,
            self.holds_on,
            self.supplies_terms,
            self.authority_effect,
        ) == (
            other.node_id,
            other.holds_on,
            other.supplies_terms,
            other.authority_effect,
        )

    @classmethod
    def create(
        cls,
        node_id: str,
        holds_on: Sequence[str],
        supplies_terms: Sequence[tuple[str, str]] = (),
    ) -> Result[Terms, DomainError]:
        if not node_id.strip():
            return Err(DomainError("INVALID_NODE_ID", "node_id must be non-empty"), refusal=True)
        if not holds_on:
            return Err(DomainError("EMPTY_TERMS", "holds_on must be non-empty"), refusal=True)
        cleaned = [item.strip() for item in holds_on if item.strip()]
        if len(cleaned) != len(holds_on):
            return Err(
                DomainError("EMPTY_TERMS", "holds_on cannot contain blank entries"),
                refusal=True,
            )
        links = tuple((str(src), str(dst)) for src, dst in supplies_terms)
        return Ok(cls(node_id=node_id, holds_on=_dedupe_strs(cleaned), supplies_terms=links))


@dataclass(frozen=True, slots=True)
class DimensionalSignature:
    """Exact dimensional exponent signature in [L, M, T] and edge-square homogeneity."""

    length: int = 0
    mass: int = 0
    time: int = 0
    edge_square_degree: int = 0

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DimensionalSignature):
            return False
        return (self.length, self.mass, self.time, self.edge_square_degree) == (
            other.length,
            other.mass,
            other.time,
            other.edge_square_degree,
        )

    def is_scale_free(self) -> bool:
        return (self.length, self.mass, self.time, self.edge_square_degree) == (0, 0, 0, 0)


@dataclass(frozen=True, slots=True)
class ExternalScaleTerms:
    """Explicit external scale/clock/mass Terms breaking conformal scaling invariance."""

    length_scale: Fraction | None = None
    time_scale: Fraction | None = None
    mass_scale: Fraction | None = None
    anchor_edge: tuple[int, int] | None = None
    anchor_interval_sq: Fraction | None = None
    relativistic_c_one: bool = False
    provider_id: str = "external_scale_provider"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ExternalScaleTerms):
            return False
        return (
            self.length_scale,
            self.time_scale,
            self.mass_scale,
            self.anchor_edge,
            self.anchor_interval_sq,
            self.relativistic_c_one,
            self.provider_id,
            self.authority_effect,
        ) == (
            other.length_scale,
            other.time_scale,
            other.mass_scale,
            other.anchor_edge,
            other.anchor_interval_sq,
            other.relativistic_c_one,
            other.provider_id,
            other.authority_effect,
        )

    @classmethod
    def empty(cls) -> ExternalScaleTerms:
        return cls()

    @classmethod
    def create(
        cls,
        *,
        length_scale: object | None = None,
        time_scale: object | None = None,
        mass_scale: object | None = None,
        anchor_edge: object | None = None,
        anchor_interval_sq: object | None = None,
        relativistic_c_one: object = False,
        provider_id: str = "external_scale_provider",
    ) -> Result[ExternalScaleTerms, DomainError]:
        if not isinstance(relativistic_c_one, bool):
            return Err(
                DomainError("INVALID_CONTRACT_ARG", "relativistic_c_one must be bool"),
                refusal=True,
            )
        parsed_scales: list[Fraction | None] = []
        for raw, name in (
            (length_scale, "length_scale"),
            (time_scale, "time_scale"),
            (mass_scale, "mass_scale"),
        ):
            if raw is None:
                parsed_scales.append(None)
                continue
            res = _parse_pos_rational(raw, name, "NONPOSITIVE_SCALE_TERM")
            if isinstance(res, Err):
                return res
            parsed_scales.append(res.value)
        anchor_res = _parse_anchor_pair(anchor_edge, anchor_interval_sq)
        if isinstance(anchor_res, Err):
            return anchor_res
        norm_edge, norm_val = anchor_res.value
        return Ok(
            cls(
                length_scale=parsed_scales[0],
                time_scale=parsed_scales[1],
                mass_scale=parsed_scales[2],
                anchor_edge=norm_edge,
                anchor_interval_sq=norm_val,
                relativistic_c_one=relativistic_c_one,
                provider_id=provider_id,
            )
        )

    def supplied_term_names(self) -> tuple[str, ...]:
        names: list[str] = []
        if self.length_scale is not None:
            names.append("length_scale")
        if self.time_scale is not None:
            names.append("time_scale")
        if self.mass_scale is not None:
            names.append("mass_scale")
        if self.anchor_interval_sq is not None:
            names.append("conformal_gauge_scale")
        if self.relativistic_c_one:
            names.append("relativistic_c_one")
        return tuple(names)

    def dimension_rank(self) -> int:
        has_l = self.length_scale is not None
        has_t = self.time_scale is not None
        has_m = self.mass_scale is not None
        rank_lt = (1 if has_l else 0) + (1 if has_t else 0)
        if rank_lt == 0 and self.anchor_interval_sq is not None:
            rank_lt = 1
        return min(2, rank_lt) + (1 if has_m else 0)


def _parse_anchor_pair(
    anchor_edge: object | None,
    anchor_interval_sq: object | None,
) -> Result[tuple[tuple[int, int] | None, Fraction | None], DomainError]:
    if (anchor_edge is None) != (anchor_interval_sq is None):
        return Err(
            DomainError(
                "INCOMPLETE_ANCHOR_TERM",
                "anchor_edge and anchor_interval_sq must both be supplied or both omitted",
            ),
            refusal=True,
        )
    if anchor_edge is None:
        return Ok((None, None))
    edge_res = _canonical_edge(anchor_edge, "anchor_edge")
    if isinstance(edge_res, Err):
        return edge_res
    val_res = _parse_rational(anchor_interval_sq, "anchor_interval_sq")
    if isinstance(val_res, Err):
        return val_res
    if val_res.value == 0:
        return Err(
            DomainError(
                "ZERO_ANCHOR_INTERVAL",
                "Null edge interval cannot fix conformal dilation gauge",
            ),
            refusal=True,
        )
    return Ok((edge_res.value, val_res.value))


def _normalize_edge_map(
    edge_squares: Mapping[tuple[int, int], object],
) -> Result[dict[tuple[int, int], Fraction], DomainError]:
    if not edge_squares:
        return Err(DomainError("EMPTY_EDGE_TABLE", "edge_squares must be non-empty"), refusal=True)
    normalized: dict[tuple[int, int], Fraction] = {}
    for raw_edge, raw_val in edge_squares.items():
        edge_res = _canonical_edge(raw_edge, "edge")
        if isinstance(edge_res, Err):
            return edge_res
        val_res = _parse_rational(raw_val, f"edge_squares[{raw_edge!r}]")
        if isinstance(val_res, Err):
            return val_res
        edge = edge_res.value
        if edge in normalized and normalized[edge] != val_res.value:
            return Err(
                DomainError(
                    "CONFLICTING_EDGE_VALUE",
                    f"Conflicting values for undirected edge {edge}",
                ),
                refusal=True,
            )
        normalized[edge] = val_res.value
    return Ok(normalized)


def _normalize_four_simplices(
    four_simplices: Sequence[Sequence[int]],
    edge_map: Mapping[tuple[int, int], Fraction],
) -> Result[tuple[tuple[int, int, int, int, int], ...], DomainError]:
    normalized: list[tuple[int, int, int, int, int]] = []
    for idx, simplex in enumerate(four_simplices):
        if len(simplex) != 5:
            return Err(
                DomainError("INVALID_FOUR_SIMPLEX", f"four_simplices[{idx}] must have 5 vertices"),
                refusal=True,
            )
        verts: list[int] = []
        for v_idx, v in enumerate(simplex):
            v_res = _parse_int_vertex(v, f"four_simplices[{idx}][{v_idx}]")
            if isinstance(v_res, Err):
                return v_res
            verts.append(v_res.value)
        sorted_verts = tuple(sorted(set(verts)))
        if len(sorted_verts) != 5:
            return Err(
                DomainError(
                    "INVALID_FOUR_SIMPLEX",
                    f"four_simplices[{idx}] vertices must be distinct",
                ),
                refusal=True,
            )
        for a in range(5):
            for b in range(a + 1, 5):
                edge = (sorted_verts[a], sorted_verts[b])
                if edge not in edge_map:
                    return Err(
                        DomainError(
                            "MISSING_SIMPLEX_EDGE",
                            f"Missing edge {edge} for 4-simplex {sorted_verts}",
                        ),
                        refusal=True,
                    )
        normalized.append((
            sorted_verts[0],
            sorted_verts[1],
            sorted_verts[2],
            sorted_verts[3],
            sorted_verts[4],
        ))
    return Ok(tuple(normalized))


_DEFAULT_CONFORMAL_TERMS = Terms(
    node_id="conformal_edge_table",
    holds_on=("conformal_ratio_class", "causal_order"),
)


@dataclass(frozen=True, slots=True)
class ConformalEdgeTable:
    """Intrinsic signed squared-interval table quotiented by positive scale."""

    edges: tuple[tuple[int, int], ...]
    edge_squares: tuple[tuple[tuple[int, int], Fraction], ...]
    four_simplices: tuple[tuple[int, int, int, int, int], ...] = ()
    terms: Terms = _DEFAULT_CONFORMAL_TERMS
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ConformalEdgeTable):
            return False
        return (
            self.edges,
            self.edge_squares,
            self.four_simplices,
            self.terms,
            self.authority_effect,
        ) == (
            other.edges,
            other.edge_squares,
            other.four_simplices,
            other.terms,
            other.authority_effect,
        )

    @classmethod
    def from_edge_squares(
        cls,
        edge_squares: Mapping[tuple[int, int], object],
        four_simplices: Sequence[Sequence[int]] = (),
        *,
        terms: Terms | None = None,
    ) -> Result[ConformalEdgeTable, DomainError]:
        norm_res = _normalize_edge_map(edge_squares)
        if isinstance(norm_res, Err):
            return norm_res
        norm_map = norm_res.value
        simp_res = _normalize_four_simplices(four_simplices, norm_map)
        if isinstance(simp_res, Err):
            return simp_res
        sorted_edges = tuple(sorted(norm_map))
        pairs = tuple((edge, norm_map[edge]) for edge in sorted_edges)
        return Ok(
            cls(
                edges=sorted_edges,
                edge_squares=pairs,
                four_simplices=simp_res.value,
                terms=terms if terms is not None else _DEFAULT_CONFORMAL_TERMS,
            )
        )

    def to_dict(self) -> dict[tuple[int, int], Fraction]:
        return dict(self.edge_squares)

    def causal_cones(self) -> dict[tuple[int, int], CausalCharacter]:
        return {edge: _classify_causal(val) for edge, val in self.edge_squares}

    def projective_ratio(
        self,
        edge_a: tuple[int, int],
        edge_b: tuple[int, int],
    ) -> Result[Fraction, DomainError]:
        ea_res = _canonical_edge(edge_a, "edge_a")
        if isinstance(ea_res, Err):
            return ea_res
        eb_res = _canonical_edge(edge_b, "edge_b")
        if isinstance(eb_res, Err):
            return eb_res
        edge_map = self.to_dict()
        if ea_res.value not in edge_map:
            return Err(DomainError("UNKNOWN_EDGE", f"Unknown edge {ea_res.value}"), refusal=True)
        if eb_res.value not in edge_map:
            return Err(DomainError("UNKNOWN_EDGE", f"Unknown edge {eb_res.value}"), refusal=True)
        denom = edge_map[eb_res.value]
        if denom == 0:
            return Err(
                DomainError("ZERO_EDGE_DENOMINATOR", f"Edge {eb_res.value} is null (0)"),
                refusal=True,
            )
        return Ok(edge_map[ea_res.value] / denom)

    def projective_ratios(
        self,
        reference_edge: tuple[int, int] | None = None,
    ) -> Result[dict[tuple[int, int], Fraction], DomainError]:
        edge_map = self.to_dict()
        if reference_edge is None:
            ref = next((e for e, val in self.edge_squares if val != 0), None)
            if ref is None:
                return Err(
                    DomainError("ALL_NULL_EDGES", "All edges are null; no ratio reference exists"),
                    refusal=True,
                )
        else:
            ref_res = _canonical_edge(reference_edge, "reference_edge")
            if isinstance(ref_res, Err):
                return ref_res
            ref = ref_res.value
            if ref not in edge_map:
                return Err(DomainError("UNKNOWN_EDGE", f"Unknown edge {ref}"), refusal=True)
            if edge_map[ref] == 0:
                return Err(
                    DomainError("ZERO_EDGE_DENOMINATOR", f"Reference edge {ref} is null (0)"),
                    refusal=True,
                )
        denom = edge_map[ref]
        return Ok({edge: val / denom for edge, val in self.edge_squares})

    def canonical_representative(self) -> ConformalEdgeTable:
        ref_val = next((abs(val) for _, val in self.edge_squares if val != 0), None)
        if ref_val is None or ref_val == 1:
            return self
        scaled_pairs = tuple((edge, val / ref_val) for edge, val in self.edge_squares)
        return ConformalEdgeTable(
            edges=self.edges,
            edge_squares=scaled_pairs,
            four_simplices=self.four_simplices,
            terms=self.terms,
        )

    def rescale(self, lam: object) -> Result[ConformalEdgeTable, DomainError]:
        lam_res = _parse_pos_rational(lam, "lam", "NONPOSITIVE_RESCALING")
        if isinstance(lam_res, Err):
            return lam_res
        factor = lam_res.value
        scaled_pairs = tuple((edge, factor * val) for edge, val in self.edge_squares)
        return Ok(
            ConformalEdgeTable(
                edges=self.edges,
                edge_squares=scaled_pairs,
                four_simplices=self.four_simplices,
                terms=self.terms,
            )
        )

    def rescale_vertex_weyl(
        self,
        vertex_factors: Mapping[int, object],
    ) -> Result[ConformalEdgeTable, DomainError]:
        parsed_v: dict[int, Fraction] = {}
        for u, v in self.edges:
            for vertex in (u, v):
                if vertex in parsed_v:
                    continue
                if vertex not in vertex_factors:
                    return Err(
                        DomainError(
                            "MISSING_WEYL_FACTOR",
                            f"Missing positive Weyl factor for vertex {vertex}",
                        ),
                        refusal=True,
                    )
                f_res = _parse_pos_rational(
                    vertex_factors[vertex],
                    f"vertex_factors[{vertex}]",
                    "NONPOSITIVE_RESCALING",
                )
                if isinstance(f_res, Err):
                    return f_res
                parsed_v[vertex] = f_res.value
        scaled = tuple(
            ((u, v), parsed_v[u] * parsed_v[v] * val) for (u, v), val in self.edge_squares
        )
        return Ok(
            ConformalEdgeTable(
                edges=self.edges,
                edge_squares=scaled,
                four_simplices=self.four_simplices,
                terms=self.terms,
            )
        )

    def cross_ratio(
        self,
        e_ac: tuple[int, int],
        e_bd: tuple[int, int],
        e_ad: tuple[int, int],
        e_bc: tuple[int, int],
    ) -> Result[Fraction, DomainError]:
        parsed: list[tuple[int, int]] = []
        edge_map = self.to_dict()
        for raw, name in ((e_ac, "e_ac"), (e_bd, "e_bd"), (e_ad, "e_ad"), (e_bc, "e_bc")):
            e_res = _canonical_edge(raw, name)
            if isinstance(e_res, Err):
                return e_res
            if e_res.value not in edge_map:
                return Err(
                    DomainError("UNKNOWN_EDGE", f"Unknown edge {e_res.value}"),
                    refusal=True,
                )
            parsed.append(e_res.value)
        denom = edge_map[parsed[2]] * edge_map[parsed[3]]
        if denom == 0:
            return Err(
                DomainError("ZERO_EDGE_DENOMINATOR", "Cross-ratio denominator edge is null"),
                refusal=True,
            )
        return Ok((edge_map[parsed[0]] * edge_map[parsed[1]]) / denom)

    def zero_rel(self, other: ConformalEdgeTable) -> Result[bool, DomainError]:
        if self.edges != other.edges:
            return Err(
                DomainError("EDGE_SET_MISMATCH", "Edge tables have distinct edge sets"),
                refusal=True,
            )
        return Ok(
            self.canonical_representative().edge_squares
            == other.canonical_representative().edge_squares
        )

    def lift_with_scale_terms(
        self,
        scale_terms: ExternalScaleTerms,
    ) -> Result[ConformalEdgeTable, DomainError]:
        if scale_terms.anchor_edge is None or scale_terms.anchor_interval_sq is None:
            return Err(
                DomainError(
                    "MISSING_ANCHOR_TERM",
                    "ExternalScaleTerms must specify anchor_edge and anchor_interval_sq",
                ),
                refusal=True,
            )
        edge_map = self.to_dict()
        anchor = scale_terms.anchor_edge
        if anchor not in edge_map:
            return Err(DomainError("UNKNOWN_EDGE", f"Anchor edge {anchor} missing"), refusal=True)
        current_val = edge_map[anchor]
        if current_val == 0:
            return Err(
                DomainError("ZERO_ANCHOR_INTERVAL", f"Table edge {anchor} is null (0)"),
                refusal=True,
            )
        lam = scale_terms.anchor_interval_sq / current_val
        if lam <= 0:
            return Err(
                DomainError(
                    "CAUSAL_SIGN_CONFLICT",
                    f"Anchor sign conflicts with edge {anchor} sign",
                ),
                refusal=True,
            )
        new_holds = _dedupe_strs(
            self.terms.holds_on
            + ("external_ruler_calibration",)
            + scale_terms.supplied_term_names()
        )
        new_links = self.terms.supplies_terms + ((scale_terms.provider_id, self.terms.node_id),)
        lifted_terms = Terms(
            node_id=f"{self.terms.node_id}_calibrated",
            holds_on=new_holds,
            supplies_terms=new_links,
        )
        scaled_pairs = tuple((edge, lam * val) for edge, val in self.edge_squares)
        return Ok(
            ConformalEdgeTable(
                edges=self.edges,
                edge_squares=scaled_pairs,
                four_simplices=self.four_simplices,
                terms=lifted_terms,
            )
        )


def _lookup_edge_sq(
    u: int,
    v: int,
    edge_squares: Mapping[tuple[int, int], Fraction],
) -> Result[Fraction, DomainError]:
    if u == v:
        return Ok(Fraction(0))
    key = (u, v) if u < v else (v, u)
    if key not in edge_squares:
        return Err(DomainError("MISSING_SIMPLEX_EDGE", f"Missing edge {key}"), refusal=True)
    return Ok(edge_squares[key])


def cayley_menger_matrix(
    vertices: Sequence[int],
    edge_squares: Mapping[tuple[int, int], Fraction],
) -> Result[list[list[Fraction]], DomainError]:
    """Construct exact rational bordered Cayley-Menger matrix for `vertices`."""
    if len(vertices) < 2:
        return Err(
            DomainError("INVALID_SIMPLEX", "Need at least 2 vertices for Cayley-Menger matrix"),
            refusal=True,
        )
    if len(set(vertices)) != len(vertices):
        return Err(
            DomainError("INVALID_SIMPLEX", "Simplex vertices must be distinct"),
            refusal=True,
        )
    n = len(vertices)
    mat: list[list[Fraction]] = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        mat[0][i] = Fraction(1)
        mat[i][0] = Fraction(1)
    for i in range(n):
        for j in range(i + 1, n):
            sq_res = _lookup_edge_sq(vertices[i], vertices[j], edge_squares)
            if isinstance(sq_res, Err):
                return sq_res
            mat[i + 1][j + 1] = sq_res.value
            mat[j + 1][i + 1] = sq_res.value
    return Ok(mat)


def _find_pivot_row(work: list[list[Fraction]], col: int, size: int) -> int | None:
    for r in range(col, size):
        if work[r][col] != 0:
            return r
    return None


def _det_exact(mat: Sequence[Sequence[Fraction]]) -> Fraction:
    size = len(mat)
    work = [list(row) for row in mat]
    sign = 1
    det = Fraction(1)
    for col in range(size):
        pivot_row = _find_pivot_row(work, col, size)
        if pivot_row is None:
            return Fraction(0)
        if pivot_row != col:
            work[col], work[pivot_row] = work[pivot_row], work[col]
            sign = -sign
        pivot = work[col][col]
        det *= pivot
        for r in range(col + 1, size):
            factor = work[r][col] / pivot
            if factor == 0:
                continue
            for c in range(col, size):
                work[r][c] -= factor * work[col][c]
    return sign * det


def cayley_menger_det(
    vertices: Sequence[int],
    edge_squares: Mapping[tuple[int, int], Fraction],
) -> Result[Fraction, DomainError]:
    """Compute exact rational Cayley-Menger determinant for `vertices`."""
    mat_res = cayley_menger_matrix(vertices, edge_squares)
    if isinstance(mat_res, Err):
        return mat_res
    return Ok(_det_exact(mat_res.value))


def simplex_squared_volume(
    vertices: Sequence[int],
    edge_squares: Mapping[tuple[int, int], Fraction],
) -> Result[Fraction, DomainError]:
    """Compute exact rational signed squared d-volume V_d^2 from det(CM_d)."""
    det_res = cayley_menger_det(vertices, edge_squares)
    if isinstance(det_res, Err):
        return det_res
    d = len(vertices) - 1
    fact = 1
    for k in range(2, d + 1):
        fact *= k
    denom = ((-1) ** (d + 1)) * (2**d) * (fact * fact)
    return Ok(det_res.value / denom)


def _minor_cofactor(mat: Sequence[Sequence[Fraction]], r: int, c: int) -> Fraction:
    sub = [
        [mat[i][j] for j in range(len(mat)) if j != c]
        for i in range(len(mat))
        if i != r
    ]
    sign = 1 if (r + c) % 2 == 0 else -1
    return sign * _det_exact(sub)


def hinge_dihedral_cos_sq_invariant(
    four_simplex: tuple[int, int, int, int, int],
    hinge_triangle: tuple[int, int, int],
    edge_squares: Mapping[tuple[int, int], Fraction],
) -> Result[dict[str, object], DomainError]:
    """Compute scale-free 4D dihedral/boost cos^2 invariant at a triangle hinge."""
    if len(set(four_simplex)) != 5:
        return Err(
            DomainError("INVALID_FOUR_SIMPLEX", "4-simplex must have 5 distinct vertices"),
            refusal=True,
        )
    if len(set(hinge_triangle)) != 3 or not set(hinge_triangle).issubset(four_simplex):
        return Err(
            DomainError(
                "INVALID_HINGE_TRIANGLE",
                "hinge_triangle must have 3 distinct vertices inside four_simplex",
            ),
            refusal=True,
        )
    opposite = [idx for idx, v in enumerate(four_simplex) if v not in hinge_triangle]
    ia, ib = opposite[0] + 1, opposite[1] + 1
    cm_res = cayley_menger_matrix(four_simplex, edge_squares)
    if isinstance(cm_res, Err):
        return cm_res
    cm_mat = cm_res.value
    c_aa = _minor_cofactor(cm_mat, ia, ia)
    c_bb = _minor_cofactor(cm_mat, ib, ib)
    if c_aa == 0 or c_bb == 0:
        return Err(
            DomainError(
                "DEGENERATE_FACET_FOR_HINGE",
                f"Degenerate facet cofactor opposite hinge {hinge_triangle}",
            ),
            refusal=True,
        )
    c_ab = _minor_cofactor(cm_mat, ia, ib)
    denom = c_aa * c_bb
    cos_sq = (c_ab * c_ab) / denom
    cofactor_sign = 0 if c_ab == 0 else (1 if c_ab > 0 else -1)
    facet_denom_sign = 1 if denom > 0 else -1
    return Ok(
        {
            "hinge": hinge_triangle,
            "cos_sq_ratio": cos_sq,
            "cofactor_sign": cofactor_sign,
            "facet_denom_sign": facet_denom_sign,
            "signed_cos_sq_ratio": Fraction(cofactor_sign) * cos_sq,
            "authority_effect": "None",
        }
    )


@dataclass(frozen=True, slots=True)
class ActiveObstruction:
    """Explicit witness of Retained AND ZeroRel AND Guarded blocking quotient descent."""

    observable: str
    retained: bool
    zero_rel: bool
    guarded: bool
    witness_scale_factor: Fraction
    missing_terms: tuple[str, ...]
    rank_deficit: int
    reason: str
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ActiveObstruction):
            return False
        return (
            self.observable,
            self.retained,
            self.zero_rel,
            self.guarded,
            self.witness_scale_factor,
            self.missing_terms,
            self.rank_deficit,
            self.reason,
            self.authority_effect,
        ) == (
            other.observable,
            other.retained,
            other.zero_rel,
            other.guarded,
            other.witness_scale_factor,
            other.missing_terms,
            other.rank_deficit,
            other.reason,
            other.authority_effect,
        )

    def is_active(self) -> bool:
        return self.retained and self.zero_rel and self.guarded


@dataclass(frozen=True, slots=True)
class ObservableDescentEntry:
    """Per-observable classification under the conformal quotient and supplied scale Terms."""

    observable_kind: ObservableKind
    dimensional_signature: DimensionalSignature
    descends: bool
    class_constant: bool
    quotient_value: object | None
    obstruction: ActiveObstruction | None
    required_terms: tuple[str, ...]
    supplied_terms: tuple[str, ...]
    terms: Terms
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ObservableDescentEntry):
            return False
        return (
            self.observable_kind,
            self.dimensional_signature,
            self.descends,
            self.class_constant,
            self.quotient_value,
            self.obstruction,
            self.required_terms,
            self.supplied_terms,
            self.terms,
            self.authority_effect,
        ) == (
            other.observable_kind,
            other.dimensional_signature,
            other.descends,
            other.class_constant,
            other.quotient_value,
            other.obstruction,
            other.required_terms,
            other.supplied_terms,
            other.terms,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class GravitationalDescentReport:
    """Aggregate Gravitational Descent Dichotomy report over a ConformalEdgeTable."""

    entries: tuple[ObservableDescentEntry, ...]
    descending_observables: tuple[ObservableKind, ...]
    obstructed_observables: tuple[ObservableKind, ...]
    supplied_scale_rank: int
    target_basis_rank: int
    overall_rank_deficit: int
    minimal_missing_terms: tuple[str, ...]
    dichotomy_holds: bool
    terms: Terms
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, GravitationalDescentReport):
            return False
        return (
            self.entries,
            self.descending_observables,
            self.obstructed_observables,
            self.supplied_scale_rank,
            self.target_basis_rank,
            self.overall_rank_deficit,
            self.minimal_missing_terms,
            self.dichotomy_holds,
            self.terms,
            self.authority_effect,
        ) == (
            other.entries,
            other.descending_observables,
            other.obstructed_observables,
            other.supplied_scale_rank,
            other.target_basis_rank,
            other.overall_rank_deficit,
            other.minimal_missing_terms,
            other.dichotomy_holds,
            other.terms,
            other.authority_effect,
        )


_OBSERVABLE_SPECS: dict[ObservableKind, tuple[DimensionalSignature, tuple[str, ...]]] = {
    ObservableKind.DIHEDRAL_BOOST_RATIO: (DimensionalSignature(0, 0, 0, 0), ()),
    ObservableKind.CAUSAL_CONE: (DimensionalSignature(0, 0, 0, 0), ()),
    ObservableKind.WEYL_ANISOTROPY_RATIO: (DimensionalSignature(0, 0, 0, 0), ()),
    ObservableKind.NULL_FOCUSING_SIGN: (DimensionalSignature(0, 0, 0, 0), ()),
    ObservableKind.PROJECTIVE_EDGE_RATIO: (DimensionalSignature(0, 0, 0, 0), ()),
    ObservableKind.PROPER_LENGTH_SQ: (DimensionalSignature(2, 0, 0, 1), ("length_scale",)),
    ObservableKind.PROPER_AREA_SQ: (DimensionalSignature(4, 0, 0, 2), ("length_scale",)),
    ObservableKind.PROPER_VOLUME_SQ: (DimensionalSignature(8, 0, 0, 4), ("length_scale",)),
    ObservableKind.CLOCK_PROPER_TIME_SQ: (DimensionalSignature(0, 0, 2, 1), ("time_scale",)),
    ObservableKind.KRETSCHMANN_SCALAR: (DimensionalSignature(0, 0, -4, -2), ("time_scale",)),
    ObservableKind.MASS_SCALE_OBSERVABLE: (DimensionalSignature(0, 1, 0, 0), ("mass_scale",)),
    ObservableKind.PLANCK_ACTION_HBAR: (
        DimensionalSignature(2, 1, -1, 0),
        ("length_scale", "time_scale", "mass_scale"),
    ),
    ObservableKind.NEWTON_GRAVITY_G: (
        DimensionalSignature(3, -1, -2, 0),
        ("length_scale", "time_scale", "mass_scale"),
    ),
}


def _parse_observable_list(
    observables: Sequence[ObservableKind | str] | None,
) -> Result[tuple[ObservableKind, ...], DomainError]:
    if observables is None:
        return Ok(tuple(ObservableKind))
    parsed: list[ObservableKind] = []
    for item in observables:
        if isinstance(item, ObservableKind):
            parsed.append(item)
            continue
        try:
            parsed.append(ObservableKind(str(item)))
        except ValueError:
            return Err(
                DomainError("UNKNOWN_OBSERVABLE", f"Unknown observable kind: {item!r}"),
                refusal=True,
            )
    return Ok(tuple(parsed))


def _heron16(a: Fraction, b: Fraction, c: Fraction) -> Fraction:
    return 2 * a * b + 2 * b * c + 2 * c * a - a * a - b * b - c * c


def _eval_simplex_dihedrals(
    s4: tuple[int, int, int, int, int],
    edge_map: Mapping[tuple[int, int], Fraction],
) -> Result[tuple[tuple[tuple[int, int, int], Fraction | None], ...], DomainError]:
    results: list[tuple[tuple[int, int, int], Fraction | None]] = []
    for hinge in combinations(s4, 3):
        res = hinge_dihedral_cos_sq_invariant(s4, hinge, edge_map)
        if isinstance(res, Ok):
            raw_val = res.value["cos_sq_ratio"]
            val = raw_val if isinstance(raw_val, Fraction) else None
            results.append((hinge, val))
        elif res.error.code == "DEGENERATE_FACET_FOR_HINGE":
            results.append((hinge, None))
        else:
            return res
    return Ok(tuple(results))


def _eval_dihedral_boost_ratio(
    table: ConformalEdgeTable,
) -> Result[object | None, DomainError]:
    if not table.four_simplices:
        return Ok(None)
    edge_map = table.to_dict()
    if len(table.four_simplices) == 1:
        res = _eval_simplex_dihedrals(table.four_simplices[0], edge_map)
        if isinstance(res, Err):
            return res
        return Ok(res.value)
    all_res: list[
        tuple[
            tuple[int, int, int, int, int],
            tuple[tuple[tuple[int, int, int], Fraction | None], ...],
        ]
    ] = []
    for s4 in table.four_simplices:
        res = _eval_simplex_dihedrals(s4, edge_map)
        if isinstance(res, Err):
            return res
        all_res.append((s4, res.value))
    return Ok(tuple(all_res))


def _weyl_ratio_from_triple(a1: Fraction, a2: Fraction, a3: Fraction) -> Fraction | None:
    den = a1 * a1 + a2 * a2 + a3 * a3
    if den == 0:
        return None
    num = (a1 - a2) ** 2 + (a2 - a3) ** 2 + (a3 - a1) ** 2
    return num / den


def _simplex_weyl_anisotropy(
    s4: tuple[int, int, int, int, int],
    edge_map: Mapping[tuple[int, int], Fraction],
) -> Fraction | None:
    edge_vals = [edge_map[(min(s4[0], s4[k]), max(s4[0], s4[k]))] for k in (1, 2, 3, 4)]
    spatial = [val for val in edge_vals if val >= 0]
    if len(spatial) == 3:
        return _weyl_ratio_from_triple(spatial[0], spatial[1], spatial[2])
    return _weyl_ratio_from_triple(edge_vals[1], edge_vals[2], edge_vals[3])


def _eval_weyl_anisotropy(table: ConformalEdgeTable) -> object | None:
    edge_map = table.to_dict()
    if len(table.four_simplices) == 1:
        return _simplex_weyl_anisotropy(table.four_simplices[0], edge_map)
    if len(table.four_simplices) > 1:
        return tuple((s4, _simplex_weyl_anisotropy(s4, edge_map)) for s4 in table.four_simplices)
    if len(table.edge_squares) >= 3:
        return _weyl_ratio_from_triple(
            table.edge_squares[0][1],
            table.edge_squares[1][1],
            table.edge_squares[2][1],
        )
    return None


def _table_weyl_curvature_proxy(table: ConformalEdgeTable) -> Fraction | None:
    if not table.four_simplices:
        raw = _eval_weyl_anisotropy(table)
        return raw if isinstance(raw, Fraction) else None
    edge_map = table.to_dict()
    if len(table.four_simplices) == 1:
        return _simplex_weyl_anisotropy(table.four_simplices[0], edge_map)
    vals: list[Fraction] = []
    for s4 in table.four_simplices:
        val = _simplex_weyl_anisotropy(s4, edge_map)
        if val is not None:
            vals.append(val)
    if not vals:
        return None
    return sum(vals, Fraction(0)) / len(vals)


def _simplex_null_focusing_sign(
    s4: tuple[int, int, int, int, int],
    edge_map: Mapping[tuple[int, int], Fraction],
) -> str:
    f1 = _heron16(
        edge_map[(min(s4[0], s4[1]), max(s4[0], s4[1]))],
        edge_map[(min(s4[0], s4[2]), max(s4[0], s4[2]))],
        edge_map[(min(s4[1], s4[2]), max(s4[1], s4[2]))],
    )
    f2 = _heron16(
        edge_map[(min(s4[0], s4[3]), max(s4[0], s4[3]))],
        edge_map[(min(s4[0], s4[4]), max(s4[0], s4[4]))],
        edge_map[(min(s4[3], s4[4]), max(s4[3], s4[4]))],
    )
    if f2 < f1:
        return "focusing"
    if f2 == f1:
        return "stationary"
    return "defocusing"


def _eval_null_focusing_sign(table: ConformalEdgeTable) -> object:
    edge_map = table.to_dict()
    if len(table.four_simplices) == 1:
        return _simplex_null_focusing_sign(table.four_simplices[0], edge_map)
    if len(table.four_simplices) > 1:
        return tuple(
            (s4, _simplex_null_focusing_sign(s4, edge_map)) for s4 in table.four_simplices
        )
    f1 = abs(table.edge_squares[0][1])
    f2 = abs(table.edge_squares[-1][1])
    if f2 < f1:
        return "focusing"
    if f2 == f1:
        return "stationary"
    return "defocusing"


def _eval_projective_edge_ratio(
    table: ConformalEdgeTable,
    reference_edge: tuple[int, int] | None,
) -> Result[object | None, DomainError]:
    if reference_edge is not None:
        ratios_res = table.projective_ratios(reference_edge)
        if isinstance(ratios_res, Err):
            return ratios_res
        val: object | None = ratios_res.value[table.edges[0]]
        return Ok(val)
    nz_edge = next((e for e, val in table.edge_squares if val != 0), None)
    if nz_edge is None:
        none_val: object | None = None
        return Ok(none_val)
    ratio_res = table.projective_ratio(table.edges[0], nz_edge)
    if isinstance(ratio_res, Err):
        return ratio_res
    ratio_val: object | None = ratio_res.value
    return Ok(ratio_val)


def _eval_scale_free(
    kind: ObservableKind,
    table: ConformalEdgeTable,
    reference_edge: tuple[int, int] | None,
) -> Result[object | None, DomainError]:
    if kind is ObservableKind.CAUSAL_CONE:
        return Ok(tuple((edge, char.value) for edge, char in table.causal_cones().items()))
    if kind is ObservableKind.PROJECTIVE_EDGE_RATIO:
        return _eval_projective_edge_ratio(table, reference_edge)
    if kind is ObservableKind.DIHEDRAL_BOOST_RATIO:
        return _eval_dihedral_boost_ratio(table)
    if kind is ObservableKind.WEYL_ANISOTROPY_RATIO:
        return Ok(_eval_weyl_anisotropy(table))
    return Ok(_eval_null_focusing_sign(table))


def _missing_table_geom_terms(has_anchor: bool, has_l: bool) -> tuple[str, ...]:
    if has_anchor:
        return ()
    return ("conformal_gauge_scale",) if has_l else ("length_scale",)


def _missing_table_clock_terms(has_anchor: bool, has_clock: bool) -> tuple[str, ...]:
    if has_anchor and has_clock:
        return ()
    if not has_anchor and has_clock:
        return ("conformal_gauge_scale",)
    return ("time_scale",)


def _missing_dimensional_terms(
    required: tuple[str, ...],
    *,
    has_l: bool,
    has_t: bool,
    has_m: bool,
) -> tuple[str, ...]:
    available = {
        "length_scale": has_l,
        "time_scale": has_t,
        "mass_scale": has_m,
    }
    return tuple(req for req in required if not available.get(req, False))


def _missing_terms_for_observable(
    kind: ObservableKind,
    required: tuple[str, ...],
    scale_terms: ExternalScaleTerms,
) -> tuple[str, ...]:
    has_anchor = (
        scale_terms.anchor_edge is not None and scale_terms.anchor_interval_sq is not None
    )
    has_timelike_anchor = (
        has_anchor
        and scale_terms.anchor_interval_sq is not None
        and scale_terms.anchor_interval_sq < 0
    )
    has_l = scale_terms.length_scale is not None
    has_t = scale_terms.time_scale is not None
    has_m = scale_terms.mass_scale is not None
    has_clock = has_t or has_timelike_anchor or (
        scale_terms.relativistic_c_one and (has_l or has_anchor)
    )
    if kind in (
        ObservableKind.PROPER_LENGTH_SQ,
        ObservableKind.PROPER_AREA_SQ,
        ObservableKind.PROPER_VOLUME_SQ,
    ):
        return _missing_table_geom_terms(has_anchor, has_l)
    if kind in (ObservableKind.CLOCK_PROPER_TIME_SQ, ObservableKind.KRETSCHMANN_SCALAR):
        return _missing_table_clock_terms(has_anchor, has_clock)
    return _missing_dimensional_terms(
        required,
        has_l=has_l,
        has_t=has_t or (scale_terms.relativistic_c_one and has_l),
        has_m=has_m,
    )


def _resolve_t_unit(scale_terms: ExternalScaleTerms) -> Fraction:
    if scale_terms.time_scale is not None:
        return scale_terms.time_scale
    if scale_terms.relativistic_c_one and scale_terms.length_scale is not None:
        return scale_terms.length_scale
    return Fraction(1)


def _find_clock_edge_sq(
    table: ConformalEdgeTable,
    scale_terms: ExternalScaleTerms,
) -> Fraction | None:
    if scale_terms.anchor_edge is not None:
        av = table.to_dict().get(scale_terms.anchor_edge)
        if av is not None and av < 0:
            return av
    for _, val in table.edge_squares:
        if val < 0:
            return val
    if all(val == 0 for _, val in table.edge_squares):
        return Fraction(0)
    return None


def _find_ref_edge_sq(
    table: ConformalEdgeTable,
    scale_terms: ExternalScaleTerms,
) -> Fraction | None:
    if scale_terms.anchor_edge is not None:
        av = table.to_dict().get(scale_terms.anchor_edge)
        if av is not None and av != 0:
            return av
    for _, val in table.edge_squares:
        if val < 0:
            return val
    for _, val in table.edge_squares:
        if val != 0:
            return val
    return None


def _eval_proper_volume_sq(
    table: ConformalEdgeTable,
    l_unit: Fraction,
) -> Result[object, DomainError]:
    l8 = l_unit**8
    if not table.four_simplices:
        return Ok((table.edge_squares[0][1] ** 4) * l8)
    edge_map = table.to_dict()
    if len(table.four_simplices) == 1:
        v_res = simplex_squared_volume(table.four_simplices[0], edge_map)
        if isinstance(v_res, Err):
            return v_res
        return Ok(v_res.value * l8)
    vols: list[tuple[tuple[int, int, int, int, int], Fraction]] = []
    for s4 in table.four_simplices:
        v_res = simplex_squared_volume(s4, edge_map)
        if isinstance(v_res, Err):
            return v_res
        vols.append((s4, v_res.value * l8))
    return Ok(tuple(vols))


def _eval_kretschmann_value(
    table: ConformalEdgeTable,
    scale_terms: ExternalScaleTerms,
    t_unit: Fraction,
    kretschmann_num: Fraction | None,
) -> Fraction | None:
    ref_sq = _find_ref_edge_sq(table, scale_terms)
    if ref_sq is None:
        return None
    denom = (ref_sq * (t_unit**2)) ** 2
    if kretschmann_num is not None:
        return kretschmann_num / denom
    weyl = _table_weyl_curvature_proxy(table)
    if weyl is None:
        return None
    return weyl / denom


def _eval_table_metric_value(
    kind: ObservableKind,
    table: ConformalEdgeTable,
    scale_terms: ExternalScaleTerms,
    kretschmann_num: Fraction | None,
) -> Result[object | None, DomainError]:
    l_unit = scale_terms.length_scale if scale_terms.length_scale is not None else Fraction(1)
    if kind is ObservableKind.PROPER_LENGTH_SQ:
        return Ok(table.edge_squares[0][1] * (l_unit**2))
    if kind is ObservableKind.PROPER_AREA_SQ:
        return Ok((table.edge_squares[0][1] ** 2) * (l_unit**4))
    if kind is ObservableKind.PROPER_VOLUME_SQ:
        return _eval_proper_volume_sq(table, l_unit)
    t_unit = _resolve_t_unit(scale_terms)
    if kind is ObservableKind.CLOCK_PROPER_TIME_SQ:
        clock_sq = _find_clock_edge_sq(table, scale_terms)
        return Ok(None if clock_sq is None else abs(clock_sq) * (t_unit**2))
    return Ok(_eval_kretschmann_value(table, scale_terms, t_unit, kretschmann_num))


def _eval_dimensional_value(
    kind: ObservableKind,
    scale_terms: ExternalScaleTerms,
) -> Result[Fraction, DomainError]:
    m0 = scale_terms.mass_scale
    if m0 is None:
        return Err(
            DomainError("MISSING_DIMENSIONAL_SCALE", "mass_scale is required"),
            refusal=True,
        )
    if kind is ObservableKind.MASS_SCALE_OBSERVABLE:
        return Ok(m0)
    l0 = scale_terms.length_scale
    has_t = scale_terms.time_scale is not None or (
        scale_terms.relativistic_c_one and l0 is not None
    )
    t0 = _resolve_t_unit(scale_terms) if has_t else None
    if l0 is None or t0 is None:
        return Err(
            DomainError(
                "MISSING_DIMENSIONAL_SCALE",
                "length_scale and time_scale are required",
            ),
            refusal=True,
        )
    if kind is ObservableKind.PLANCK_ACTION_HBAR:
        return Ok((l0**2) * m0 / t0)
    return Ok((l0**3) / (m0 * (t0**2)))


def _classify_scale_free_entry(
    kind: ObservableKind,
    sig: DimensionalSignature,
    table: ConformalEdgeTable,
    rescaled_table: ConformalEdgeTable,
    scale_terms: ExternalScaleTerms,
    reference_edge: tuple[int, int] | None,
) -> Result[ObservableDescentEntry, DomainError]:
    base_res = _eval_scale_free(kind, table, reference_edge)
    if isinstance(base_res, Err):
        return base_res
    scaled_res = _eval_scale_free(kind, rescaled_table, reference_edge)
    if isinstance(scaled_res, Err):
        return scaled_res
    is_const = base_res.value == scaled_res.value
    return Ok(
        ObservableDescentEntry(
            observable_kind=kind,
            dimensional_signature=sig,
            descends=is_const,
            class_constant=is_const,
            quotient_value=base_res.value if is_const else None,
            obstruction=None,
            required_terms=(),
            supplied_terms=scale_terms.supplied_term_names(),
            terms=table.terms,
        )
    )


def _classify_table_metric_entry(
    kind: ObservableKind,
    sig: DimensionalSignature,
    required: tuple[str, ...],
    table_pair: tuple[ConformalEdgeTable, ConformalEdgeTable],
    cal_pair: tuple[ConformalEdgeTable, ConformalEdgeTable],
    scale_terms: ExternalScaleTerms,
    probe_lam: Fraction,
    kretschmann_num: Fraction | None,
) -> Result[ObservableDescentEntry, DomainError]:
    supplied = scale_terms.supplied_term_names()
    missing = _missing_terms_for_observable(kind, required, scale_terms)
    eval_base, eval_scaled = table_pair if missing else cal_pair
    base_res = _eval_table_metric_value(kind, eval_base, scale_terms, kretschmann_num)
    if isinstance(base_res, Err):
        return base_res
    scaled_res = _eval_table_metric_value(kind, eval_scaled, scale_terms, kretschmann_num)
    if isinstance(scaled_res, Err):
        return scaled_res
    if base_res.value == scaled_res.value:
        return Ok(
            ObservableDescentEntry(
                observable_kind=kind,
                dimensional_signature=sig,
                descends=True,
                class_constant=True,
                quotient_value=base_res.value,
                obstruction=None,
                required_terms=required,
                supplied_terms=supplied,
                terms=eval_base.terms,
            )
        )
    eff_missing = missing if missing else ("conformal_gauge_scale",)
    obstr = ActiveObstruction(
        observable=kind.value,
        retained=True,
        zero_rel=True,
        guarded=True,
        witness_scale_factor=probe_lam,
        missing_terms=eff_missing,
        rank_deficit=len(eff_missing),
        reason=f"{kind.value} fails ClassConstant under lam={probe_lam} without {eff_missing}",
    )
    return Ok(
        ObservableDescentEntry(
            observable_kind=kind,
            dimensional_signature=sig,
            descends=False,
            class_constant=False,
            quotient_value=None,
            obstruction=obstr,
            required_terms=required,
            supplied_terms=supplied,
            terms=table_pair[0].terms,
        )
    )


def _classify_dimensional_entry(
    kind: ObservableKind,
    sig: DimensionalSignature,
    required: tuple[str, ...],
    table: ConformalEdgeTable,
    calibrated_table: ConformalEdgeTable,
    scale_terms: ExternalScaleTerms,
    probe_lam: Fraction,
) -> Result[ObservableDescentEntry, DomainError]:
    supplied = scale_terms.supplied_term_names()
    missing = _missing_terms_for_observable(kind, required, scale_terms)
    if not missing:
        val_res = _eval_dimensional_value(kind, scale_terms)
        if isinstance(val_res, Err):
            return val_res
        return Ok(
            ObservableDescentEntry(
                observable_kind=kind,
                dimensional_signature=sig,
                descends=True,
                class_constant=True,
                quotient_value=val_res.value,
                obstruction=None,
                required_terms=required,
                supplied_terms=supplied,
                terms=calibrated_table.terms,
            )
        )
    obstr = ActiveObstruction(
        observable=kind.value,
        retained=True,
        zero_rel=True,
        guarded=True,
        witness_scale_factor=probe_lam,
        missing_terms=missing,
        rank_deficit=len(missing),
        reason=f"{kind.value} fails ClassConstant under lam={probe_lam} without {missing}",
    )
    return Ok(
        ObservableDescentEntry(
            observable_kind=kind,
            dimensional_signature=sig,
            descends=False,
            class_constant=False,
            quotient_value=None,
            obstruction=obstr,
            required_terms=required,
            supplied_terms=supplied,
            terms=table.terms,
        )
    )


def _resolve_kretschmann_numerator(
    kasner_exponents: Sequence[object] | None,
    kretschmann_numerator: object | None,
) -> Result[Fraction | None, DomainError]:
    exp_k: Fraction | None = None
    if kasner_exponents is not None:
        exp_res = _validate_kasner_exponents(kasner_exponents)
        if isinstance(exp_res, Err):
            return exp_res
        p = exp_res.value
        exp_k = Fraction(-16) * p[0] * p[1] * p[2]
    k_num: Fraction | None = None
    if kretschmann_numerator is not None:
        k_res = _parse_rational(kretschmann_numerator, "kretschmann_numerator")
        if isinstance(k_res, Err):
            return k_res
        k_num = k_res.value
    if exp_k is not None and k_num is not None and exp_k != k_num:
        return Err(
            DomainError(
                "CONFLICTING_CURVATURE_DATUM",
                f"kasner_exponents yield {exp_k}, conflicting with kretschmann_numerator={k_num}",
            ),
            refusal=True,
        )
    return Ok(exp_k if exp_k is not None else k_num)


def _calibrate_table_pair(
    table: ConformalEdgeTable,
    rescaled_table: ConformalEdgeTable,
    active_terms: ExternalScaleTerms,
) -> Result[tuple[ConformalEdgeTable, ConformalEdgeTable], DomainError]:
    if active_terms.anchor_edge is None:
        return Ok((table, rescaled_table))
    cal_base = table.lift_with_scale_terms(active_terms)
    if isinstance(cal_base, Err):
        return cal_base
    cal_scaled = rescaled_table.lift_with_scale_terms(active_terms)
    if isinstance(cal_scaled, Err):
        return cal_scaled
    return Ok((cal_base.value, cal_scaled.value))


def _classify_all_entries(
    observables: tuple[ObservableKind, ...],
    table_pair: tuple[ConformalEdgeTable, ConformalEdgeTable],
    cal_pair: tuple[ConformalEdgeTable, ConformalEdgeTable],
    active_terms: ExternalScaleTerms,
    reference_edge: tuple[int, int] | None,
    probe_lam: Fraction,
    kretschmann_num: Fraction | None,
) -> Result[tuple[ObservableDescentEntry, ...], DomainError]:
    entries: list[ObservableDescentEntry] = []
    for kind in observables:
        sig, required = _OBSERVABLE_SPECS[kind]
        if sig.is_scale_free() and not required:
            entry_res = _classify_scale_free_entry(
                kind, sig, table_pair[0], table_pair[1], active_terms, reference_edge
            )
        elif sig.edge_square_degree != 0:
            entry_res = _classify_table_metric_entry(
                kind, sig, required, table_pair, cal_pair, active_terms, probe_lam, kretschmann_num
            )
        else:
            entry_res = _classify_dimensional_entry(
                kind, sig, required, table_pair[0], cal_pair[0], active_terms, probe_lam
            )
        if isinstance(entry_res, Err):
            return entry_res
        entries.append(entry_res.value)
    return Ok(tuple(entries))


def _build_descent_report(
    entries: tuple[ObservableDescentEntry, ...],
    active_terms: ExternalScaleTerms,
    report_terms: Terms,
) -> GravitationalDescentReport:
    descending = tuple(e.observable_kind for e in entries if e.descends)
    obstructed = tuple(e.observable_kind for e in entries if not e.descends)
    missing_union = _dedupe_strs(
        [m for e in entries if e.obstruction for m in e.obstruction.missing_terms]
    )
    dichotomy_ok = all(
        e.descends
        for e in entries
        if e.dimensional_signature.is_scale_free() and not e.required_terms
    )
    return GravitationalDescentReport(
        entries=entries,
        descending_observables=descending,
        obstructed_observables=obstructed,
        supplied_scale_rank=active_terms.dimension_rank(),
        target_basis_rank=3,
        overall_rank_deficit=len(missing_union),
        minimal_missing_terms=missing_union,
        dichotomy_holds=dichotomy_ok,
        terms=report_terms,
    )


def classify_observable_descent(
    table: ConformalEdgeTable,
    observables: Sequence[ObservableKind | str] | None = None,
    *,
    scale_terms: ExternalScaleTerms | None = None,
    reference_edge: tuple[int, int] | None = None,
    probe_scale_factor: object = Fraction(2),
    kasner_exponents: Sequence[object] | None = None,
    kretschmann_numerator: object | None = None,
) -> Result[GravitationalDescentReport, DomainError]:
    """Classify observables under conformal quotient descent vs ActiveObstruction."""
    probe_res = _parse_pos_rational(probe_scale_factor, "probe_scale_factor", "INVALID_PROBE_SCALE")
    if isinstance(probe_res, Err):
        return probe_res
    probe_lam = probe_res.value
    if probe_lam == 1:
        return Err(
            DomainError("INVALID_PROBE_SCALE", "probe_scale_factor must differ from 1"),
            refusal=True,
        )
    obs_res = _parse_observable_list(observables)
    if isinstance(obs_res, Err):
        return obs_res
    k_res = _resolve_kretschmann_numerator(kasner_exponents, kretschmann_numerator)
    if isinstance(k_res, Err):
        return k_res
    active_terms = scale_terms if scale_terms is not None else ExternalScaleTerms.empty()
    rescaled_res = table.rescale(probe_lam)
    if isinstance(rescaled_res, Err):
        return rescaled_res
    cal_res = _calibrate_table_pair(table, rescaled_res.value, active_terms)
    if isinstance(cal_res, Err):
        return cal_res
    entries_res = _classify_all_entries(
        obs_res.value,
        (table, rescaled_res.value),
        cal_res.value,
        active_terms,
        reference_edge,
        probe_lam,
        k_res.value,
    )
    if isinstance(entries_res, Err):
        return entries_res
    return Ok(_build_descent_report(entries_res.value, active_terms, cal_res.value[0].terms))


@dataclass(frozen=True, slots=True)
class KasnerPinchStep:
    """Exact rational state of the discrete Kasner 4-simplex at pinch parameter u."""

    u_param: Fraction
    proper_time_t: Fraction
    table: ConformalEdgeTable
    causal_cones: tuple[tuple[tuple[int, int], str], ...]
    isotropic_plane_ratio: Fraction | None
    anisotropic_cross_ratio: Fraction
    spatial_volume_sq: Fraction
    four_volume_sq: Fraction
    kretschmann_scalar: Fraction
    descent_report: GravitationalDescentReport
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, KasnerPinchStep):
            return False
        return (
            self.u_param,
            self.proper_time_t,
            self.table,
            self.causal_cones,
            self.isotropic_plane_ratio,
            self.anisotropic_cross_ratio,
            self.spatial_volume_sq,
            self.four_volume_sq,
            self.kretschmann_scalar,
            self.descent_report,
            self.authority_effect,
        ) == (
            other.u_param,
            other.proper_time_t,
            other.table,
            other.causal_cones,
            other.isotropic_plane_ratio,
            other.anisotropic_cross_ratio,
            other.spatial_volume_sq,
            other.four_volume_sq,
            other.kretschmann_scalar,
            other.descent_report,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class KasnerPinchReport:
    """Aggregate report of conformal-ratio continuation vs metric degeneration as s_e -> 0+."""

    pinch_mode: str
    exponents: tuple[Fraction, Fraction, Fraction]
    time_power_denominator: int
    steps: tuple[KasnerPinchStep, ...]
    causal_cones_continue_cleanly: bool
    conformal_class_invariant: bool
    equal_exponent_ratios_continue: bool
    null_focusing_sign_invariant: bool
    metric_continuation_fails_at_pinch: bool
    minimal_external_scale_terms_for_metric: tuple[str, ...]
    minimal_external_scale_terms_for_lmt: tuple[str, ...]
    metric_rank_deficit: int
    lmt_rank_deficit: int
    terms: Terms
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, KasnerPinchReport):
            return False
        return (
            self.pinch_mode,
            self.exponents,
            self.time_power_denominator,
            self.steps,
            self.causal_cones_continue_cleanly,
            self.conformal_class_invariant,
            self.equal_exponent_ratios_continue,
            self.null_focusing_sign_invariant,
            self.metric_continuation_fails_at_pinch,
            self.minimal_external_scale_terms_for_metric,
            self.minimal_external_scale_terms_for_lmt,
            self.metric_rank_deficit,
            self.lmt_rank_deficit,
            self.terms,
            self.authority_effect,
        ) == (
            other.pinch_mode,
            other.exponents,
            other.time_power_denominator,
            other.steps,
            other.causal_cones_continue_cleanly,
            other.conformal_class_invariant,
            other.equal_exponent_ratios_continue,
            other.null_focusing_sign_invariant,
            other.metric_continuation_fails_at_pinch,
            other.minimal_external_scale_terms_for_metric,
            other.minimal_external_scale_terms_for_lmt,
            other.metric_rank_deficit,
            other.lmt_rank_deficit,
            other.terms,
            other.authority_effect,
        )


def _validate_kasner_exponents(
    exponents: Sequence[object],
) -> Result[tuple[Fraction, Fraction, Fraction], DomainError]:
    if len(exponents) != 3:
        return Err(
            DomainError("INVALID_EXPONENTS", "Expected exactly 3 Kasner exponents"),
            refusal=True,
        )
    vals: list[Fraction] = []
    for idx, item in enumerate(exponents):
        res = _parse_rational(item, f"exponents[{idx}]")
        if isinstance(res, Err):
            return res
        vals.append(res.value)
    if sum(vals, Fraction(0)) != 1 or sum((x * x for x in vals), Fraction(0)) != 1:
        return Err(
            DomainError(
                "INVALID_KASNER_EXPONENTS",
                f"Exponents {vals} violate sum(p)=1 and sum(p^2)=1",
            ),
            refusal=True,
        )
    return Ok((vals[0], vals[1], vals[2]))


def _kasner_power_denominator(exponents: tuple[Fraction, Fraction, Fraction]) -> int:
    denom = 1
    for p in exponents:
        denom = _lcm(denom, (2 * p).denominator)
    return denom


def _orthogonal_kasner_edge_squares(
    p: tuple[Fraction, Fraction, Fraction],
    denom: int,
    u: Fraction,
) -> dict[tuple[int, int], Fraction]:
    s0: dict[int, Fraction] = {
        1: u ** int(2 * denom * p[0]),
        2: u ** int(2 * denom * p[1]),
        3: u ** int(2 * denom * p[2]),
        4: Fraction(-1),
    }
    edges: dict[tuple[int, int], Fraction] = {(0, i): s0[i] for i in range(1, 5)}
    for i in range(1, 5):
        for j in range(i + 1, 5):
            edges[(i, j)] = s0[i] + s0[j]
    return edges


def _isotropic_plane_ratio(
    p: tuple[Fraction, Fraction, Fraction],
    edge_map: Mapping[tuple[int, int], Fraction],
) -> Fraction | None:
    if p[0] == p[1]:
        return edge_map[(0, 1)] / edge_map[(0, 2)]
    if p[0] == p[2]:
        return edge_map[(0, 1)] / edge_map[(0, 3)]
    if p[1] == p[2]:
        return edge_map[(0, 2)] / edge_map[(0, 3)]
    return None


def _kasner_step_from_table(
    u: Fraction,
    t_val: Fraction,
    p: tuple[Fraction, Fraction, Fraction],
    table: ConformalEdgeTable,
    scale_terms: ExternalScaleTerms | None,
) -> Result[KasnerPinchStep, DomainError]:
    edge_map = table.to_dict()
    v3_res = simplex_squared_volume((0, 1, 2, 3), edge_map)
    if isinstance(v3_res, Err):
        return v3_res
    v4_res = simplex_squared_volume((0, 1, 2, 3, 4), edge_map)
    if isinstance(v4_res, Err):
        return v4_res
    descent_res = classify_observable_descent(
        table,
        scale_terms=scale_terms,
        kasner_exponents=p,
    )
    if isinstance(descent_res, Err):
        return descent_res
    iso_ratio = _isotropic_plane_ratio(p, edge_map)
    aniso_ratio = edge_map[(0, 1)] / edge_map[(0, 3)]
    kretschmann = Fraction(-16) * p[0] * p[1] * p[2] / (t_val**4)
    cones = tuple((e, char.value) for e, char in table.causal_cones().items())
    return Ok(
        KasnerPinchStep(
            u_param=u,
            proper_time_t=t_val,
            table=table,
            causal_cones=cones,
            isotropic_plane_ratio=iso_ratio,
            anisotropic_cross_ratio=aniso_ratio,
            spatial_volume_sq=v3_res.value,
            four_volume_sq=v4_res.value,
            kretschmann_scalar=kretschmann,
            descent_report=descent_res.value,
        )
    )


def _build_pinch_steps(
    p: tuple[Fraction, Fraction, Fraction],
    denom: int,
    u_vals: Sequence[Fraction],
    pinch_mode: str,
    scale_terms: ExternalScaleTerms | None,
) -> Result[list[KasnerPinchStep], DomainError]:
    base_edges = _orthogonal_kasner_edge_squares(p, denom, Fraction(1, 2))
    base_res = ConformalEdgeTable.from_edge_squares(base_edges, ((0, 1, 2, 3, 4),))
    if isinstance(base_res, Err):
        return base_res
    steps: list[KasnerPinchStep] = []
    for u in u_vals:
        t_val = u**denom
        if pinch_mode == "anisotropic_kasner":
            edges = _orthogonal_kasner_edge_squares(p, denom, u)
            tbl_res = ConformalEdgeTable.from_edge_squares(edges, ((0, 1, 2, 3, 4),))
        else:
            tbl_res = base_res.value.rescale(u * u)
        if isinstance(tbl_res, Err):
            return tbl_res
        step_res = _kasner_step_from_table(u, t_val, p, tbl_res.value, scale_terms)
        if isinstance(step_res, Err):
            return step_res
        steps.append(step_res.value)
    return Ok(steps)


def kasner_pinch_continuation(
    exponents: Sequence[object] = (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
    u_values: Sequence[object] = (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 16)),
    *,
    scale_terms: ExternalScaleTerms | None = None,
    pinch_mode: str = "anisotropic_kasner",
) -> Result[KasnerPinchReport, DomainError]:
    """Evaluate discrete Kasner s_e -> 0+ continuation and minimal ExternalScaleTerms."""
    if pinch_mode not in {"anisotropic_kasner", "isotropic_conformal_pinch"}:
        return Err(
            DomainError("INVALID_PINCH_MODE", f"Unsupported pinch_mode: {pinch_mode!r}"),
            refusal=True,
        )
    exp_res = _validate_kasner_exponents(exponents)
    if isinstance(exp_res, Err):
        return exp_res
    if not u_values:
        return Err(DomainError("EMPTY_U_VALUES", "u_values must be non-empty"), refusal=True)
    parsed_u: list[Fraction] = []
    for idx, raw_u in enumerate(u_values):
        u_res = _parse_pos_rational(raw_u, f"u_values[{idx}]", "NONPOSITIVE_TIME")
        if isinstance(u_res, Err):
            return u_res
        parsed_u.append(u_res.value)
    p = exp_res.value
    denom = _kasner_power_denominator(p)
    steps_res = _build_pinch_steps(p, denom, parsed_u, pinch_mode, scale_terms)
    if isinstance(steps_res, Err):
        return steps_res
    steps = steps_res.value
    cones_ok = all(s.causal_cones == steps[0].causal_cones for s in steps)
    conformal_ok = all(
        (steps[0].table.zero_rel(s.table) == Ok(True)) for s in steps
    )
    iso_ok = steps[0].isotropic_plane_ratio is not None and all(
        s.isotropic_plane_ratio == steps[0].isotropic_plane_ratio for s in steps
    )
    focus_idx = ObservableKind.NULL_FOCUSING_SIGN
    focus_vals = [
        next(e.quotient_value for e in s.descent_report.entries if e.observable_kind is focus_idx)
        for s in steps
    ]
    focus_ok = all(v == focus_vals[0] for v in focus_vals)
    metric_fails = len(steps) >= 2 and (
        abs(steps[-1].four_volume_sq) < abs(steps[0].four_volume_sq)
        or steps[-1].kretschmann_scalar > steps[0].kretschmann_scalar
    )
    last_rep = steps[-1].descent_report
    metric_kinds = {
        ObservableKind.PROPER_LENGTH_SQ,
        ObservableKind.PROPER_AREA_SQ,
        ObservableKind.PROPER_VOLUME_SQ,
        ObservableKind.CLOCK_PROPER_TIME_SQ,
        ObservableKind.KRETSCHMANN_SCALAR,
    }
    metric_missing = _dedupe_strs(
        [
            m
            for e in last_rep.entries
            if e.observable_kind in metric_kinds and e.obstruction is not None
            for m in e.obstruction.missing_terms
        ]
    )
    lmt_missing = last_rep.minimal_missing_terms
    terms = Terms(
        node_id="kasner_pinch_continuation",
        holds_on=("conformal_ratio_class", "causal_order", "kasner_vacuum_exponents"),
        supplies_terms=last_rep.terms.supplies_terms,
    )
    return Ok(
        KasnerPinchReport(
            pinch_mode=pinch_mode,
            exponents=p,
            time_power_denominator=denom,
            steps=tuple(steps),
            causal_cones_continue_cleanly=cones_ok,
            conformal_class_invariant=conformal_ok,
            equal_exponent_ratios_continue=iso_ok,
            null_focusing_sign_invariant=focus_ok,
            metric_continuation_fails_at_pinch=metric_fails,
            minimal_external_scale_terms_for_metric=metric_missing,
            minimal_external_scale_terms_for_lmt=lmt_missing,
            metric_rank_deficit=len(metric_missing),
            lmt_rank_deficit=len(lmt_missing),
            terms=terms,
        )
    )


__all__ = [
    "ActiveObstruction",
    "CausalCharacter",
    "ConformalEdgeTable",
    "DimensionalSignature",
    "ExternalScaleTerms",
    "GravitationalDescentReport",
    "KasnerPinchReport",
    "KasnerPinchStep",
    "ObservableDescentEntry",
    "ObservableKind",
    "Terms",
    "cayley_menger_det",
    "cayley_menger_matrix",
    "classify_observable_descent",
    "hinge_dihedral_cos_sq_invariant",
    "kasner_pinch_continuation",
    "simplex_squared_volume",
]
