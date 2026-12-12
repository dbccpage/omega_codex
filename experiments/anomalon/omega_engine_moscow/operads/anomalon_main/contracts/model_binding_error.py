from __future__ import annotations

from dataclasses import dataclass, replace
import hashlib
import json
from .operad_realization_v1_support import (
    PLANAR,
    PROFILE,
    REINDEXED,
    _equal,
    _operation,
    _port,
    _request_model,
    canonical,
    canonical_id,
    realize_native_result,
    sha,
)


class ModelBindingError(ValueError):
    """The actual native structure does not realize this exact request."""
