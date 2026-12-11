from __future__ import annotations

"""A content-addressed, cryptographically chained receipt ledger.

`EPIC-OE-OEWAS-005` states the **Immutable Ledger Law**: past receipts and audit
entries are append-only and cryptographically chained.

`SqliteUnitOfWork` already provides WAL mode, `synchronous=FULL`, a 30-second
busy timeout, an idempotency table, and a transactional outbox. Its `events_v3`
table is append-only *by convention* -- nothing chains the rows and nothing
prevents an `UPDATE`.

So this module supplies the half that was missing, and supplies it structurally:

* Each entry carries `prev_digest`, and its own `entry_digest` is
  `BLAKE3(sequence || prev_digest || payload)`. Editing any payload breaks every
  digest after it.
* `UPDATE` and `DELETE` are refused **by SQLite triggers**, not by this class.
  A rule enforced only in the Python wrapper is enforced only for callers who go
  through the wrapper.

## What a chain cannot tell you

A hash chain shows that the entries you hold have not been altered relative to
one another. It **cannot detect that entries were removed from the end.** Delete
the last three receipts and what remains is a consistent chain.

That is a real limit, not an implementation gap, and pretending otherwise would
be the kind of overclaim this estate keeps finding. [`verify`] therefore reports
internal consistency only, and [`tip`] exists so a caller can pin the head
digest somewhere this ledger does not control. [`complete_against`] is that
comparison: the chain is complete only when `verify` is `INTACT` and the
observed tip equals the pin taken before the check. Reading `tip()` again at
check time does not pin anything. There is no capability sandbox on this path.
**Internal consistency is not proof of completeness**, and the docstrings say
so at every level.

AuthorityEffect: None. Chaining a receipt is not certifying what it records.
"""
import enum
import json
import sqlite3
from dataclasses import dataclass
from typing import Any, Iterator
import blake3
from .receipt_ledger_support import GENESIS_DIGEST
from .receipt_ledger_support import LEDGER_SCHEMA_VERSION
from .ledger_error import LedgerError
from .chain_status import ChainStatus
from .ledger_entry import LedgerEntry
from .chain_verdict import ChainVerdict
from .chain_completion import ChainCompletion
from .receipt_ledger_support import canonical_payload
from .receipt_ledger_support import entry_digest
from .receipt_ledger_receipt_ledger import ReceiptLedger
