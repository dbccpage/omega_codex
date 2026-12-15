from __future__ import annotations

import re
from dataclasses import dataclass, fields
from ..value_objects.identifier import OperationId
from .typed_workflow_support import _DIGEST, _ID, _collection, _identifier, _slot


class _ExactValue:
    __slots__ = ()

    def _parts(self) -> tuple:
        return tuple((getattr(self, field.name) for field in fields(self)))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self._parts() == other._parts()

    def __hash__(self) -> int:
        return hash((type(self), self._parts()))
