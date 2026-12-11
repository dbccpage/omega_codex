from collections.abc import Iterable

from omega_engine_prompt_civilization.domain.causal_witness import seal_lineage_witness
from omega_engine_prompt_civilization.use_cases.genealogy import (
    LineageEdgeV1,
    RelationshipType,
)


def witnessed_edges(pairs: Iterable[tuple[str, str]]) -> list[LineageEdgeV1]:
    relationship = RelationshipType.DIRECT_MUTATION
    return [
        LineageEdgeV1(
            parent_id=parent, child_id=child, relationship=relationship,
            witness_receipt=seal_lineage_witness(parent, child, relationship),
        )
        for parent, child in pairs
    ]
