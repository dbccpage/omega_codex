# .anomalon/sprints/001/src/core/council.py
from __future__ import annotations

from dataclasses import dataclass

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

# Note: In the sprint folder we import relative to the src root via simple imports
# or we assume the structure matches backend.
# For this file capture, we will use relative imports assuming `src` package structure.
from ..models.schema import Proposal, SignedMando
from .utils import compile_check, entropy_score, merkle_root

# from ..orchestration.anchored_planner import verify_chain_integrity
# (Circular import handling or just assuming it exists)

# To avoid circular imports during this capture, we might stub verify_chain_integrity or import inside method
# But for "Code Idea Collection" we can keep the import.

ENTROPY_THRESHOLD = 0.85  # Jester rule (normalized 0-1)


@dataclass(slots=True)
class CouncilSession:
    """
    Ephemeral session – holds a single in‑memory Ed25519 key pair.
    The key never touches disk; when the process exits the session dies.
    """
    _private_key: Ed25519PrivateKey

    @property
    def public_key_bytes(self) -> bytes:
        return self._private_key.public_key().public_bytes(
            encoding=serialization.Encoding.Raw,
            format=serialization.PublicFormat.Raw,
        )

    @classmethod
    def new(cls) -> "CouncilSession":
        return cls(Ed25519PrivateKey.generate())

    def _jester_check(self, proposal: Proposal) -> None:
        for step in proposal.steps:
            if entropy_score(step) < ENTROPY_THRESHOLD:
                raise ValueError(
                    f"Jester rejects step with low entropy (score={entropy_score(step):.2f})"
                )

    def _oracle_check(self, proposal: Proposal) -> None:
        for step in proposal.steps:
            if not compile_check(step):
                raise ValueError("Oracle rejects step that does not compile")

    def _sign_root(self, root_hash: str) -> SignedMando:
        signature = self._private_key.sign(root_hash.encode())
        return SignedMando(
            root_hash=root_hash,
            signature=signature,
            signer_pubkey=self.public_key_bytes,
        )

    def ratify(self, proposal: Proposal) -> SignedMando:
        # Import here to avoid circular dependency in "idea" phase
        from ..orchestration.anchored_planner import verify_chain_integrity

        if not verify_chain_integrity(proposal):
            raise ValueError("Chain integrity verification failed")

        self._jester_check(proposal)
        self._oracle_check(proposal)

        leaf_bytes = [step.to_bytes() for step in proposal.steps]
        root = merkle_root(leaf_bytes)

        return self._sign_root(root)
