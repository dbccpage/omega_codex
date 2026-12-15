from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, Optional, Sequence, Tuple
from .witness import Witness


@dataclass(frozen=True)
class ConcreteWitness(Witness):
    kind: str
    description: str
    location: Optional[str] = None
    context: Optional[str] = None

    def describe(self) -> str:
        loc = f" at {self.location}" if self.location else ""
        return f"[{self.kind}]{loc}: {self.description}"
