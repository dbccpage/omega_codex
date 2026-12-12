from __future__ import annotations

import re
from dataclasses import dataclass, fields
from ..value_objects.identifier import OperationId
from .typed_workflow_support import _DIGEST, _ID, _collection, _identifier, _slot
from ._exact_value import _ExactValue


@dataclass(frozen=True, slots=True, eq=False)
class WorkflowNodeV1(_ExactValue):
    node_id: str
    operation_id: str
    source_digest: str
    operation_digest: str

    def __post_init__(self) -> None:
        from .workflow_shape_error import WorkflowShapeError

        _identifier(self.node_id)
        if (
            type(self.operation_id) is not str
            or str(OperationId(self.operation_id)) != self.operation_id
        ):
            raise WorkflowShapeError(
                "operation IDs use the existing exact bounded declaration carrier"
            )
        for digest in (self.source_digest, self.operation_digest):
            if type(digest) is not str or _DIGEST.fullmatch(digest) is None:
                raise WorkflowShapeError("node pins must be sha256: plus 64 lowercase hex digits")
