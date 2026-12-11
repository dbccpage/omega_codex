"""Wire views of the native tree-cochain repair (omega_homology::tree_cochain).

The spanning tree, fundamental cycles, vertex potentials, cycle holonomies and
chord repair are computed by the host actions ``pfp_cochain_*``. These classes
shape the request and hold the decoded answer as exact ``Fraction`` values, so
callers keep their Python objects. A host refusal raises ``TreeCochainRefusal``
(a ``ValueError``) with the native code; there is no Python fallback.

The cycle holonomy sum ``sum_k |r_k|`` depends on the chosen cycle basis; it is
zero exactly when every basis cycle closes, and it is not Phi_1.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Mapping, Sequence

from .tree_cochain_port import call_tree_cochain

Edge = tuple[str, str]
Term = tuple[str, str, int]


def _q(text: str) -> Fraction:
    return Fraction(text)


def _number(text: str) -> int | str:
    """The int-or-string spelling the hint payload has always used."""
    return text if "/" in text else int(text)


def _edges(rows: Sequence[Sequence[str]]) -> tuple[Edge, ...]:
    return tuple((u, v) for u, v in rows)


def _cycles_wire(cycles: Sequence[Sequence[Term]]) -> list[list[list[object]]]:
    return [[[u, v, int(sign)] for u, v, sign in cycle] for cycle in cycles]


def _claims_wire(claims: Mapping[Edge, Fraction]) -> list[list[str]]:
    return [[u, v, str(value)] for (u, v), value in claims.items()]


@dataclass(frozen=True)
class CochainCarrier:
    """Finite complex: named vertices, edges and triangular faces."""

    complex_id: str
    vertices: tuple[str, ...]
    edges: tuple[tuple[str, str], ...]
    faces: tuple[tuple[str, str, str], ...]

    def __post_init__(self) -> None:
        if len(self.vertices) < 3:
            raise ValueError("Simplicial complex must contain at least 3 vertices.")
        if len(set(self.vertices)) != len(self.vertices):
            raise ValueError("Vertices must have distinct identifiers.")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.complex_id == other.complex_id
            and self.vertices == other.vertices
            and self.edges == other.edges
            and self.faces == other.faces
        )

    @property
    def vertex_count(self) -> int:
        return len(self.vertices)

    @property
    def edge_count(self) -> int:
        return len(self.edges)

    @property
    def face_count(self) -> int:
        return len(self.faces)

    @property
    def cycle_rank(self) -> int:
        """``|E| - |V| + 1`` for a connected 1-skeleton."""
        return self.edge_count - self.vertex_count + 1

    def to_wire(self) -> dict[str, Any]:
        return {
            "complex_id": self.complex_id,
            "vertices": list(self.vertices),
            "edges": [list(e) for e in self.edges],
            "faces": [list(f) for f in self.faces],
        }

    @classmethod
    def make_complete_complex(cls, n: int, prefix: str = "v") -> "CochainCarrier":
        """The complete complex K_n: every pair an edge, every triple a face."""
        if n < 3:
            raise ValueError(f"Complete complex K_n requires n >= 3, got n={n}")
        verts = tuple(f"{prefix}{i}" for i in range(n))
        edges = tuple((verts[i], verts[j]) for i in range(n) for j in range(i + 1, n))
        faces = tuple(
            (verts[i], verts[j], verts[k])
            for i in range(n)
            for j in range(i + 1, n)
            for k in range(j + 1, n)
        )
        return cls(complex_id=f"K_{n}", vertices=verts, edges=edges, faces=faces)

    @classmethod
    def make_octahedral_complex(cls) -> "CochainCarrier":
        """The octahedron: 6 vertices, 12 edges (no antipodal pair), 8 faces."""
        verts = ("x_pos", "x_neg", "y_pos", "y_neg", "z_pos", "z_neg")
        antipodal = {frozenset(("x_pos", "x_neg")), frozenset(("y_pos", "y_neg")), frozenset(("z_pos", "z_neg"))}
        edges = tuple(
            (verts[i], verts[j])
            for i in range(len(verts))
            for j in range(i + 1, len(verts))
            if frozenset((verts[i], verts[j])) not in antipodal
        )
        faces = tuple(
            (x, y, z)
            for x in ("x_pos", "x_neg")
            for y in ("y_pos", "y_neg")
            for z in ("z_pos", "z_neg")
        )
        return cls(complex_id="octahedron_S2", vertices=verts, edges=edges, faces=faces)

    def to_faces_boundary_spec(self) -> tuple[tuple[tuple[int, int, int], ...], ...]:
        """Faces as boundary terms (tail, head, sign) over vertex indices."""
        v_idx = {v: i for i, v in enumerate(self.vertices)}
        return tuple(
            ((v_idx[u], v_idx[v], 1), (v_idx[v], v_idx[w], 1), (v_idx[w], v_idx[u], 1))
            for u, v, w in self.faces
        )

    def to_simplices_spec(self) -> tuple[tuple[int, ...], ...]:
        """Faces as vertex-index tuples."""
        v_idx = {v: i for i, v in enumerate(self.vertices)}
        return tuple(tuple(v_idx[v] for v in face) for face in self.faces)

    def _homology_port(self, hom_port: Any) -> Any:
        if hom_port is None:
            from .kinds import get_homology_port

            hom_port = get_homology_port()
        if type(hom_port).__name__ == "_UnboundHomologyPort":
            raise RuntimeError("ExactHomologyPort unavailable for boundary verification")
        return hom_port

    def verify_boundary_closed(self, hom_port: Any = None) -> bool:
        """Boundary closedness through the native homology port."""
        return bool(self._homology_port(hom_port).verify_boundary_closed(self.to_faces_boundary_spec()))

    def verify_simplicial_boundary_law(self, hom_port: Any = None) -> Mapping[str, Any]:
        """The law d_1 o d_2 = 0 through the native homology port."""
        return self._homology_port(hom_port).verify_simplicial_boundary_law(self.to_simplices_spec())

    def find_spanning_tree(
        self, root: str | None = None
    ) -> tuple[tuple[tuple[str, str], ...], tuple[tuple[str, str], ...]]:
        """The host's breadth-first spanning tree and the chords ``E \\ T``."""
        answer = call_tree_cochain("pfp_cochain_spanning_tree", {"carrier": self.to_wire(), "root": root})
        return _edges(answer["tree_edges"]), _edges(answer["chord_edges"])

    def find_fundamental_cycles(
        self,
        tree_edges: Sequence[tuple[str, str]],
        chord_edges: Sequence[tuple[str, str]],
    ) -> tuple[tuple[tuple[str, str, int], ...], ...]:
        """One host cycle per chord: the chord forward, then the tree path."""
        answer = call_tree_cochain(
            "pfp_cochain_fundamental_cycles",
            {
                "carrier": self.to_wire(),
                "tree_edges": [list(e) for e in tree_edges],
                "chord_edges": [list(e) for e in chord_edges],
            },
        )
        return tuple(tuple((u, v, int(s)) for u, v, s in cycle) for cycle in answer["cycles"])


@dataclass(frozen=True)
class Simplicial1Cochain:
    """Exact claims on oriented edges; reading them is the host's job."""

    claims: dict[tuple[str, str], Fraction]

    def __post_init__(self) -> None:
        for k, v in self.claims.items():
            if not isinstance(v, Fraction):
                raise TypeError(f"Cochain values must be exact Fraction, got {type(v)} for edge {k}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.claims == other.claims

    def _holonomy(self, cycles: Sequence[Sequence[Term]]) -> Mapping[str, Any]:
        return call_tree_cochain(
            "pfp_cochain_holonomy",
            {"claims": _claims_wire(self.claims), "cycles": _cycles_wire(cycles)},
        )

    def evaluate_cycle_holonomy(self, cycle: Sequence[tuple[str, str, int]]) -> Fraction:
        """The host's holonomy ``sum_e sign * c(e)`` around one cycle."""
        return _q(self._holonomy([cycle])["holonomies"][0])

    def cycle_holonomy_sum(self, cycles: Sequence[Sequence[tuple[str, str, int]]]) -> Fraction:
        """The host's ``sum_k |r_k|``; it depends on the basis and is not Phi_1."""
        return _q(self._holonomy(cycles)["holonomy_sum"])


@dataclass(frozen=True)
class CochainGradientResult:
    """Decoded host solution of one tree-cochain repair."""

    complex_id: str
    vertex_count: int
    edge_count: int
    cycle_rank: int
    tree_edges: tuple[tuple[str, str], ...]
    chord_edges: tuple[tuple[str, str], ...]
    vertex_potentials: dict[str, Fraction]
    cycle_holonomies: tuple[tuple[str, Fraction], ...]
    chord_gradient_deltas: dict[tuple[str, str], Fraction]
    repaired_cochain: dict[tuple[str, str], Fraction]
    holonomy_sum_before: Fraction
    holonomy_sum_after: Fraction
    is_exact_coboundary: bool
    hint_payload: dict[str, Any]
    prompt_guidance: str = ""

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return all(
            getattr(self, name) == getattr(other, name) for name in self.__dataclass_fields__
        )

    @classmethod
    def from_wire(cls, answer: Mapping[str, Any]) -> "CochainGradientResult":
        hint = answer["hint_payload"]
        return cls(
            complex_id=answer["complex_id"],
            vertex_count=answer["vertex_count"],
            edge_count=answer["edge_count"],
            cycle_rank=answer["cycle_rank"],
            tree_edges=_edges(answer["tree_edges"]),
            chord_edges=_edges(answer["chord_edges"]),
            vertex_potentials={v: _q(p) for v, p in answer["vertex_potentials"]},
            cycle_holonomies=tuple((n, _q(r)) for n, r in answer["cycle_holonomies"]),
            chord_gradient_deltas={(u, v): _q(d) for u, v, d in answer["chord_gradient_deltas"]},
            repaired_cochain={(u, v): _q(c) for u, v, c in answer["repaired_cochain"]},
            holonomy_sum_before=_q(answer["holonomy_sum_before"]),
            holonomy_sum_after=_q(answer["holonomy_sum_after"]),
            is_exact_coboundary=answer["is_exact_coboundary"],
            hint_payload={
                "move_type": hint["move_type"],
                "complex_id": hint["complex_id"],
                "cycle_rank": hint["cycle_rank"],
                "spanning_tree_edges": list(hint["spanning_tree_edges"]),
                "chord_edges": list(hint["chord_edges"]),
                "chord_repairs": {
                    key: {f: _number(row[f]) for f in ("current", "target", "delta")}
                    for key, row in hint["chord_repairs"]
                },
                "suggested_cut_claims": {key: _number(v) for key, v in hint["suggested_cut_claims"]},
            },
            prompt_guidance=answer["prompt_guidance"],
        )

    def to_dict(self) -> dict[str, Any]:
        def wire(value: Fraction) -> int | str:
            return _number(str(value))

        return {
            "complex_id": self.complex_id,
            "vertex_count": self.vertex_count,
            "edge_count": self.edge_count,
            "cycle_rank": self.cycle_rank,
            "tree_edges": [list(e) for e in self.tree_edges],
            "chord_edges": [list(e) for e in self.chord_edges],
            "vertex_potentials": {k: wire(v) for k, v in self.vertex_potentials.items()},
            "cycle_holonomies": [[c, wire(v)] for c, v in self.cycle_holonomies],
            "chord_gradient_deltas": {f"{u}->{v}": wire(d) for (u, v), d in self.chord_gradient_deltas.items()},
            "repaired_cochain": {f"{u}->{v}": wire(c) for (u, v), c in self.repaired_cochain.items()},
            "holonomy_sum_before": wire(self.holonomy_sum_before),
            "holonomy_sum_after": wire(self.holonomy_sum_after),
            "is_exact_coboundary": self.is_exact_coboundary,
            "hint_payload": self.hint_payload,
        }


class SimplicialCochainGradientSolver:
    """Requests potentials and chord repairs from the host."""

    @classmethod
    def compute_vertex_potentials(
        cls,
        complex_obj: CochainCarrier,
        tree_edges: Sequence[tuple[str, str]],
        cochain: Simplicial1Cochain,
        root: str | None = None,
    ) -> dict[str, Fraction]:
        """Host integration of the cochain along the tree from the root."""
        answer = call_tree_cochain(
            "pfp_cochain_potentials",
            {
                "carrier": complex_obj.to_wire(),
                "tree_edges": [list(e) for e in tree_edges],
                "claims": _claims_wire(cochain.claims),
                "root": root,
            },
        )
        return {v: _q(p) for v, p in answer["potentials"]}

    @classmethod
    def solve_gradient(
        cls,
        complex_obj: CochainCarrier,
        cochain: Simplicial1Cochain,
    ) -> CochainGradientResult:
        """Host chord repair: every chord set to its coboundary target."""
        answer = call_tree_cochain(
            "pfp_cochain_solve_gradient",
            {"carrier": complex_obj.to_wire(), "claims": _claims_wire(cochain.claims)},
        )
        return CochainGradientResult.from_wire(answer)


__all__ = [
    "CochainGradientResult",
    "Simplicial1Cochain",
    "SimplicialCochainGradientSolver",
    "CochainCarrier",
]
