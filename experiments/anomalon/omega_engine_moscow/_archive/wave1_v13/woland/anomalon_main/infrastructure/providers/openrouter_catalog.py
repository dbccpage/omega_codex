"""Public model catalog boundary; no prompt or credential is transmitted."""

import math

from .http import get_bytes
from .openai_compat import OPENROUTER_BASE_URL


def fetch_openrouter_catalog(*, timeout: float = 20.0) -> bytes:
    if type(timeout) not in (int, float) or not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("CATALOG_TIMEOUT_INVALID")
    return get_bytes(OPENROUTER_BASE_URL + "/models", {"Accept": "application/json"}, timeout, 8_000_000)
