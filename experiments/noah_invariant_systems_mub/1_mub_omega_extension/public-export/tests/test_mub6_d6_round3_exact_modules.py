from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
MUB6_ROOT = REPO_ROOT / "python"
if str(MUB6_ROOT) not in sys.path:
    sys.path.insert(0, str(MUB6_ROOT))


def test_spectraplex_shadow_exact_full_verification() -> None:
    from mub6_d6_spectraplex_shadow_exact import main
    assert main() == 0


def test_w_prime_galois_shadow_full_verification() -> None:
    from mub6_d6_w_prime_galois_shadow import main
    assert main() == 0


def test_gf8_chain_verified() -> None:
    from mub6_projector_polytope_invariants import CHAINS, verify_chain
    assert len(CHAINS[8]) == 9
    verify_chain(8, CHAINS[8])
