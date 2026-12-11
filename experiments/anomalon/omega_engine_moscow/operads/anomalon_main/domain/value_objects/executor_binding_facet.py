from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Optional
from .content_digest import ContentDigest


class ExecutorBindingFacet(str, Enum):
    UNBOUND = "Unbound"
    BOUND = "Bound"
    EXTERNAL_SERVICE = "ExternalService"
