"""Verify the exact deposit and re-elaborate the eight interval proofs."""

from hashlib import sha256
from pathlib import Path
import subprocess

PACKAGE = Path(__file__).resolve().parent
CERTIFICATE = PACKAGE / "certs" / "v_eq_iu_compact_cover.json"
EXPECTED_SHA256 = "db548f56be67ffd6f3a056a890d1b49293d6d1cb3cd10ac53b8420cdde716ca7"


def main():
    actual = sha256(CERTIFICATE.read_bytes()).hexdigest()
    if actual != EXPECTED_SHA256:
        raise SystemExit(f"{CERTIFICATE.name}: expected {EXPECTED_SHA256}, got {actual}")

    # A fresh Lean process reads the JSON again, even after an incremental build.
    subprocess.run(
        ["lake", "env", "lean", "MUBFullBridge/CompactCoverData.lean"],
        cwd=PACKAGE,
        check=True,
    )
    print(f"Verified {CERTIFICATE.name}, SHA-256 {actual}, eight arcs and 40,922 rows.")


if __name__ == "__main__":
    main()
