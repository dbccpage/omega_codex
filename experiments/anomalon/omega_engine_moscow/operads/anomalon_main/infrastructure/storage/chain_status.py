from __future__ import annotations

import enum
import json
import sqlite3
from dataclasses import dataclass
from typing import Any, Iterator
import blake3
from .receipt_ledger_support import (
    GENESIS_DIGEST,
    LEDGER_SCHEMA_VERSION,
    canonical_payload,
    entry_digest,
)


class ChainStatus(enum.Enum):
    """The outcome of verifying a chain.

    `INTACT` says the entries present are mutually consistent. It does **not**
    say they are all the entries that were written -- see the module docstring.
    """

    INTACT = "INTACT"
    TAMPERED = "TAMPERED"
    EMPTY = "EMPTY"
