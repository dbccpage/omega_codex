"""Finite directed graph + incidence (d0) construction.

Port of ``finite_directed_graph.rs``. The incidence matrix is the coboundary
operator d0 : C^0 (vertices) -> C^1 (edges), with -1 at the source and +1 at
the target of each oriented edge.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Tuple

from .qmatrix import QMatrix


# Provenance alias used by the graph builder in the Rust crate.
@dataclass(frozen=True)
class TheoremProvenance:
    verification_source: str


class FiniteDirectedGraph:
    def __init__(
        self,
        num_nodes: int,
        edges: List[Tuple[int, int]],
        provenance: TheoremProvenance,
    ):
        self.num_nodes = num_nodes
        self.edges = list(edges)
        self.provenance = provenance

    @property
    def num_edges(self) -> int:
        return len(self.edges)

    def incidence_d0(self) -> QMatrix:
        """d0 : C^0 -> C^1, shape (num_edges, num_nodes)."""
        m = QMatrix.zero(self.num_edges, self.num_nodes)
        for i, (u, v) in enumerate(self.edges):
            if u == v:
                continue
            m.data[i][u] += -1
            m.data[i][v] += 1
        return m

    def find_edge(self, a: int, b: int):
        """Return (index, orientation) for the edge between a and b, or None.

        orientation = +1 if stored as (a, b), -1 if stored as (b, a).
        """
        for i, (u, v) in enumerate(self.edges):
            if (u, v) == (a, b):
                return i, 1
            if (u, v) == (b, a):
                return i, -1
        return None


class DirectedGraphBuilder:
    @staticmethod
    def from_anonymous(
        num_nodes: int, edges: List[Tuple[int, int]], provenance: TheoremProvenance
    ) -> FiniteDirectedGraph:
        for u, v in edges:
            if not (0 <= u < num_nodes and 0 <= v < num_nodes):
                raise ValueError(f"edge ({u},{v}) out of range for {num_nodes} nodes")
        return FiniteDirectedGraph(num_nodes, edges, provenance)


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_homology/src/finite_directed_graph.rs
# Rust sha256: 98b8c0f66e5775a1c88cb9bd2aa2fd18587863255bd86646f29700e04fee7f46
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from enum import Enum  # noqa: E402
from typing import Any  # noqa: E402


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


DirectedGraphError = Enum(
    "DirectedGraphError",
    {
        "NodeCountMismatch": "NodeCountMismatch",
        "InvalidNodeIndex": "InvalidNodeIndex",
        "IndexOutOfRange": "IndexOutOfRange",
        "SelfLoop": "SelfLoop",
        "DuplicateEdge": "DuplicateEdge",
        "ContainsCycles": "ContainsCycles",
    },
    type=str,
)
DirectedGraphError.__doc__ = (
    "Structural mirror of Rust ``DirectedGraphError`` variants."
)


NamedEdgeResolutionError = Enum(
    "NamedEdgeResolutionError",
    {
        "MissingNodeName": "MissingNodeName",
        "DuplicateNode": "DuplicateNode",
        "SelfLoop": "SelfLoop",
        "GraphError": "GraphError",
    },
    type=str,
)
NamedEdgeResolutionError.__doc__ = (
    "Structural mirror of Rust ``NamedEdgeResolutionError`` variants."
)


@dataclass(init=False)
class PosetWitness(_RustSurfaceObject):
    """Structural mirror of Rust ``PosetWitness``."""

    edge_hash: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("edge_hash",)
        if len(args) > len(names):
            raise TypeError("PosetWitness received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def from_pairs(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``from_pairs``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::from_pairs"
    )


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::new"
    )


def validate_poset(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_poset``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::validate_poset"
    )


def num_nodes(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``num_nodes``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::num_nodes"
    )


def node_count(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``node_count``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::node_count"
    )


def num_edges(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``num_edges``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::num_edges"
    )


def edge_count(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``edge_count``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::edge_count"
    )


def nodes(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``nodes``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::nodes"
    )


def node_index(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``node_index``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::node_index"
    )


def edges(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``edges``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::edges"
    )


def covering_edges(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``covering_edges``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::covering_edges"
    )


def build(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``build``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::build"
    )


def from_named(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``from_named``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::from_named"
    )


def from_anonymous(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``from_anonymous``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::from_anonymous"
    )


def chain(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``chain``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::chain"
    )


def ring(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``ring``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::ring"
    )


def cycle_graph(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``cycle_graph``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/finite_directed_graph.rs::cycle_graph"
    )


# END GENERATED RUST SURFACE
