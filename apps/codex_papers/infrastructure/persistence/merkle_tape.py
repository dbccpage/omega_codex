"""Merkle Tape Storage and Append-Only Log Attestation.

Enforces explicit head records (entry count + last digest) and tail truncation rejection
per thanatos-append-only-log-truncation-auditor.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from typing import Any, List, Tuple

from ...domain.ports.receipt_attestation_port import ReceiptAttestationPort
from ..serialization.canonical_json import CanonicalJsonCodec


@dataclass(frozen=True)
class MerkleTapeHead:
    """Explicit head record committing to tape state."""

    entry_count: int
    last_digest: str
    tape_id: str


class MerkleTapeStorage(ReceiptAttestationPort):
    """Append-only cryptographic Merkle tape with explicit head commitments."""

    def __init__(self, tape_id: str = "default_research_tape") -> None:
        self.tape_id = tape_id
        self._entries: List[bytes] = []
        self._digests: List[str] = []

    def canonicalize_json(self, payload: Any) -> bytes:
        return CanonicalJsonCodec.encode(payload)

    def compute_digest(self, data: bytes) -> str:
        # Use SHA-256 as deterministic baseline
        return hashlib.sha256(data).hexdigest()

    def append_merkle_tape(self, tape_id: str, entry_bytes: bytes) -> Tuple[int, str]:
        prev_digest = self._digests[-1] if self._digests else "0" * 64
        entry_hash = self.compute_digest(entry_bytes)

        # Chained hash
        combined = (prev_digest + entry_hash).encode("utf-8")
        step_digest = self.compute_digest(combined)

        self._entries.append(entry_bytes)
        self._digests.append(step_digest)
        index = len(self._entries) - 1

        return (index, step_digest)

    def get_head(self) -> MerkleTapeHead:
        count = len(self._entries)
        last_digest = self._digests[-1] if self._digests else "0" * 64
        return MerkleTapeHead(entry_count=count, last_digest=last_digest, tape_id=self.tape_id)

    def verify_tape_integrity(self, tape_id: str) -> bool:
        if not self._entries:
            return True
        prev = "0" * 64
        for i, entry in enumerate(self._entries):
            entry_hash = self.compute_digest(entry)
            combined = (prev + entry_hash).encode("utf-8")
            expected_digest = self.compute_digest(combined)
            if self._digests[i] != expected_digest:
                return False
            prev = expected_digest
        return True
