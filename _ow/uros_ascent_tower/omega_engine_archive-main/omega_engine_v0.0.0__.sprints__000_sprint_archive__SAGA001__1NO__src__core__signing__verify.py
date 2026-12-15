# src/core/signing/verify.py
import hashlib

import msgpack


def verify_payload(payload: bytes, proof_blob: bytes, secret_key: bytes) -> bool:
    """
    Re-creates the Merkle root from `payload` + `proof_blob["proof"]`
    and checks the council’s signature.
    """
    proof = msgpack.unpackb(proof_blob, raw=False)
    leaf = hashlib.sha256(b"\x00" + payload).digest()

    if not proof["proof"]:
         # Single item tree, root is leaf hash (simplified for 1 item)
         # Or handle depending on tree construction
         root = leaf
    else:
        sibling = proof["proof"][0]  # we only stored the sibling of the first leaf
        root = hashlib.sha256(b"\x01" + leaf + sibling).digest()

    # Simulated verification – replace with real PK verification
    expected_sig = hashlib.pbkdf2_hmac("sha256", root, secret_key, 100_000, dklen=32)
    return expected_sig == proof["signature"]
