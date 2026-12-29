from __future__ import annotations
from typing import Any, Optional


class ValueObjectBase:
    def __init__(self, value: int):
        self.value = value

    def __eq__(self, other: Any) -> bool:
        if type(self) is not type(other):
            return False
        return self.value == other.value
