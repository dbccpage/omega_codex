"""Anchored, optionally keyed, append-only tape.

Each entry stores the canonical bytes of its whole body (index, previous hash and
every recorded field), so nothing outside the hash can be edited. The chain root is
derived from a per-run nonce and the custody digest, so two runs never share a root.
With a key, links are HMAC-SHA256 and a verifier without the key cannot forge them;
without a key, a recomputed rewrite is caught only against an independently held
head (``expected_head``).

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import hmac
import json
from dataclasses import dataclass
from typing import Any, Iterable, Optional

from canonical_json import StrictJSONError, canonical_bytes

RESERVED = ("index", "prev")


def genesis_hash(run_nonce: str, custody_digest: str) -> str:
    if type(run_nonce) is not str or not run_nonce:
        raise ValueError("run_nonce must be a non-empty string")
    raw = (
        b"GAP007-ALPHA-TAPE\x00"
        + run_nonce.encode("utf-8")
        + b"\x00"
        + custody_digest.encode("utf-8")
    )
    return hashlib.sha256(raw).hexdigest()


def _link(body: bytes, mac_key: Optional[bytes]) -> str:
    if mac_key is None:
        return hashlib.sha256(body).hexdigest()
    return hmac.new(mac_key, body, hashlib.sha256).hexdigest()


@dataclass(frozen=True)
class TapeEntry:
    index: int
    prev_hash: str
    body: bytes
    current_hash: str

    def fields(self) -> dict[str, Any]:
        return json.loads(self.body)


def _hex(value: Any) -> bool:
    # hmac.compare_digest raises TypeError on a non-ASCII str or a non-str operand.
    return type(value) is str and value.isascii()


def verify_entries(
    entries: Iterable[TapeEntry],
    genesis: str,
    mac_key: Optional[bytes] = None,
    expected_head: Optional[tuple[int, str]] = None,
) -> bool:
    """True only for a well-formed chain from ``genesis``; never raises on hostile input."""
    prev = genesis
    n = 0
    for i, e in enumerate(entries):
        n = i + 1
        if type(e) is not TapeEntry or type(e.body) is not bytes or type(e.index) is not int:
            return False
        if not (_hex(e.prev_hash) and _hex(e.current_hash)):
            return False
        if e.index != i or not hmac.compare_digest(e.prev_hash, prev):
            return False
        try:
            fields = json.loads(e.body)
            if type(fields) is not dict or canonical_bytes(fields) != e.body:
                return False
        except (ValueError, StrictJSONError):
            return False
        if fields.get("index") != i or fields.get("prev") != prev:
            return False
        if not hmac.compare_digest(_link(e.body, mac_key), e.current_hash):
            return False
        prev = e.current_hash
    if expected_head is not None:
        try:
            length, head = expected_head
        except (TypeError, ValueError):
            return False
        if (
            type(length) is not int
            or not _hex(head)
            or n != length
            or not hmac.compare_digest(prev, head)
        ):
            return False
    return True


class AnchoredTape:
    def __init__(
        self, run_nonce: str, custody_digest: str, mac_key: Optional[bytes] = None
    ) -> None:
        if mac_key is not None and (type(mac_key) is not bytes or len(mac_key) < 16):
            raise ValueError("mac_key must be at least 16 bytes")
        self.genesis = genesis_hash(run_nonce, custody_digest)
        self._mac_key = mac_key
        self._entries: list[TapeEntry] = []

    @property
    def entries(self) -> tuple[TapeEntry, ...]:
        return tuple(self._entries)

    def __len__(self) -> int:
        return len(self._entries)

    def head(self) -> tuple[int, str]:
        # One length read, then entry n-1: an append between the two reads cannot
        # pair a length with the hash of a later entry.
        n = len(self._entries)
        return (n, self._entries[n - 1].current_hash if n else self.genesis)

    def prepare(self, fields: dict[str, Any]) -> TapeEntry:
        """Build the next entry without appending it; raises before any state changes."""
        if type(fields) is not dict or any(k in fields for k in RESERVED):
            raise ValueError("fields must be a dict without reserved keys")
        index, prev = len(self._entries), self.head()[1]
        body = canonical_bytes({"index": index, "prev": prev, **fields})
        return TapeEntry(index, prev, body, _link(body, self._mac_key))

    def append_prepared(self, entry: TapeEntry) -> None:
        if entry.index != len(self._entries) or entry.prev_hash != self.head()[1]:
            raise ValueError("stale prepared entry")
        self._entries.append(entry)

    def verify(self, expected_head: Optional[tuple[int, str]] = None) -> bool:
        return verify_entries(self._entries, self.genesis, self._mac_key, expected_head)
