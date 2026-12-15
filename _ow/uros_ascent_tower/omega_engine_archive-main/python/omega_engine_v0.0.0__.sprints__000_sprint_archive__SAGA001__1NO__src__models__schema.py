# .anomalon/sprints/001/src/models/schema.py
from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from typing import Any, Dict


def _to_json(o: Any) -> str:
    """Deterministic JSON for hashing – sorted keys, no whitespace."""
    return json.dumps(o, sort_keys=True, separators=(",", ":"))


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


@dataclass(frozen=True, slots=True)
class AnchoredStep:
    """
    Immutable step that points to its predecessor via `prev_hash`.
    `nonce` is a cheap anti‑replay field – the Jester will reject low entropy.
    """
    action_type: str
    payload: Dict[str, Any]
    prev_hash: str
    nonce: int

    def to_bytes(self) -> bytes:
        """Canonical binary representation used for hashing."""
        return _to_json(
            {
                "action_type": self.action_type,
                "payload": self.payload,
                "prev_hash": self.prev_hash,
                "nonce": self.nonce,
            }
        ).encode()


@dataclass(frozen=True, slots=True)
class Proposal:
    steps: Tuple[AnchoredStep, ...] = field(default_factory=tuple)
    goal_hash: str = ""

    def __post_init__(self) -> None:
        if not self.steps:
            raise ValueError("Proposal must contain at least one step")
        # Defensive: make sure the list is immutable
        object.__setattr__(self, "steps", tuple(self.steps))


@dataclass(frozen=True, slots=True)
class SignedMando:
    root_hash: str
    signature: bytes
    signer_pubkey: bytes

    def verify(self, pubkey_bytes: bytes) -> bool:
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

        pubkey = Ed25519PublicKey.from_public_bytes(pubkey_bytes)
        try:
            pubkey.verify(self.signature, self.root_hash.encode())
            return True
        except Exception:
            return False
