from __future__ import annotations

import re
from dataclasses import dataclass, fields
from ..value_objects.identifier import OperationId

_ID = re.compile("[a-z][a-z0-9-]{0,63}\\Z")
_DIGEST = re.compile("sha256:[0-9a-f]{64}\\Z")


def _identifier(value: object) -> None:
    from .workflow_shape_error import WorkflowShapeError

    if type(value) is not str or _ID.fullmatch(value) is None:
        raise WorkflowShapeError("workflow identifiers must be bounded lowercase names")


def _slot(value: object) -> None:
    from .workflow_shape_error import WorkflowShapeError

    if type(value) is not int or not 0 <= value < 128:
        raise WorkflowShapeError("slot must be an exact integer in [0,128)")


def _collection(value: object, kind: type, minimum: int, maximum: int) -> None:
    from .workflow_shape_error import WorkflowShapeError

    if (
        type(value) is not tuple
        or not minimum <= len(value) <= maximum
        or any((type(item) is not kind for item in value))
    ):
        raise WorkflowShapeError(f"expected bounded tuple of {kind.__name__}")
