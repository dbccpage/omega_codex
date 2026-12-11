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
from .chain_status import ChainStatus


@dataclass(frozen=True, slots=True)
class ChainVerdict:
    """What verification found.

    `checked` and `total` are a pair rather than a boolean, so a chain that
    failed at entry 3 of 900 stays distinguishable from one that failed at 899.
    """

    status: ChainStatus
    checked: int
    total: int
    detail: str

    @property
    def is_intact(self) -> bool:
        from .chain_status import ChainStatus

        return self.status is ChainStatus.INTACT
