# src/core/signing/merkle.py
import hashlib
from typing import List, Tuple


class MerkleBatchSigner:
    """
    Very small wrapper that:
    1. builds a binary Merkle tree from a list of byte-payloads,
    2. signs the root with the council's private key (simulated here with HMAC),
    3. stores the proof for later verification.
    """

    def __init__(self, secret_key: bytes | None = None):
        # In production replace `secret_key` with a real PKI key handle.
        self.secret_key = secret_key or b"council-shared-secret"
        self._proof: List[bytes] = []  # proof for the *last* batch
        self._signed_root: bytes = b""

    @staticmethod
    def _leaf_hash(data: bytes) -> bytes:
        return hashlib.sha256(b"\x00" + data).digest()

    @staticmethod
    def _node_hash(left: bytes, right: bytes) -> bytes:
        return hashlib.sha256(b"\x01" + left + right).digest()

    def _build_tree(self, leaves: List[bytes]) -> bytes:
        """Return Merkle root."""
        level = [self._leaf_hash(l) for l in leaves]
        self._proof = []  # reset proof for this batch
        while len(level) > 1:
            nxt = []
            for i in range(0, len(level), 2):
                left = level[i]
                right = level[i + 1] if i + 1 < len(level) else left
                nxt.append(self._node_hash(left, right))
                # store sibling for proof (only for the *first* leaf)
                if i == 0:
                    self._proof.append(right)
            level = nxt
        return level[0]

    def sign_batch(self, payloads: List[bytes]) -> Tuple[bytes, bytes]:
        """
        Returns the (root_hash, signature).
        The signature is stored in `self._proof_root` (internal) as well.
        """
        root = self._build_tree(payloads)
        # Simulated signature – replace with RSA/ECDSA in real code.
        signature = hashlib.pbkdf2_hmac("sha256", root, self.secret_key, 100_000, dklen=32)
        self._signed_root = signature
        return root, signature

    def get_batch_proof(self) -> bytes:
        """Serialize the proof + signed root for persistence."""
        import msgpack
        return msgpack.packb({
            "proof": self._proof,
            "signature": self._signed_root,
        })
