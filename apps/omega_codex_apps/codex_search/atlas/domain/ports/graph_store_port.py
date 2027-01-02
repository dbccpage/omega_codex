"""Domain port protocol for federated DAG v2 Graph Store operations."""

from __future__ import annotations

from typing import Any, Protocol, Sequence

from ..models import EdgeTermsDoc, EdgeTransitionV2, GraphDbLocator
from ..rop import Refusal, Result


class GraphStorePort(Protocol):
    """Protocol abstracting graph-level DAG v2 storage, neighborhood traversal, and locator resolution."""

    def upsert_subgraph(
        self,
        snapshot_revision: str,
        nodes: Sequence[dict[str, Any]],
        edges: Sequence[EdgeTransitionV2],
        terms_docs: Sequence[EdgeTermsDoc],
    ) -> Result[dict[str, Any], Refusal]:
        """Persist a subgraph of DAG v2 nodes, bidirectional edges, and terms evidence documents."""
        ...

    def query_neighborhood(
        self,
        node_id: str,
        depth: int = 2,
        include_non_deductive: bool = False,
        snapshot_revision: str | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        """Return bidirectional outgoing/incoming edges, terms docs, and connected nodes around `node_id`."""
        ...

    def resolve_locator(self, locator: GraphDbLocator) -> Result[dict[str, Any], Refusal]:
        """Resolve a GraphDbLocator pointer to its underlying node/subgraph representation."""
        ...
