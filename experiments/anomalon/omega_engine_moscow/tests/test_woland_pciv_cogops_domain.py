"""W-020 commit-reveal and W-019 four-axis claim hygiene. AuthorityEffect: None.

W-020 calls the existing witness seal and the existing Merkle root.
W-019 loads the exploit catalog. No function refuses a folded axis.
"""

from __future__ import annotations

import hashlib
import importlib.util
import sys
from pathlib import Path

import pytest

MOSCOW = Path(__file__).resolve().parents[1]


def _load(alias: str, path: Path):
    spec = importlib.util.spec_from_file_location(alias, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[alias] = module
    spec.loader.exec_module(module)
    return module


def test_t_w020_001_pciv_commit_reveal_rejects_tampered_digest() -> None:
    """The seal recomputes the digest. A changed body fails. A leaf change changes the Merkle root."""
    witness = _load(
        "w020_causal_witness",
        MOSCOW / "pciv" / "moscow" / "pciv" / "domain" / "causal_witness.py",
    )
    harvest = _load(
        "w020_harvest_record",
        MOSCOW / "operads" / "anomalon_main" / "domain" / "autopoiesis" / "harvest_record.py",
    )

    body = {"leaf": "alpha", "n": 1}
    sealed = witness.seal_causal_witness(body)
    assert sealed.receipt_sha256 == (
        "sha256:" + hashlib.sha256(sealed.canonical_body.encode("utf-8")).hexdigest()
    )
    changed = witness.canonical_witness_body({"leaf": "beta", "n": 1})
    with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED"):
        witness.SealedCausalWitness(sealed.receipt_sha256, changed)
    with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED"):
        witness.SealedCausalWitness(witness.PLACEHOLDER_WITNESS, sealed.canonical_body)

    leaf_a = harvest.HarvestRecord("a.py", "a" * 64, 1, "py", {})
    leaf_b = harvest.HarvestRecord("b.py", "b" * 64, 1, "py", {})
    leaf_b_tampered = harvest.HarvestRecord("b.py", "c" * 64, 1, "py", {})
    root = harvest.compute_merkle_root_v2((leaf_a, leaf_b))
    tampered_root = harvest.compute_merkle_root_v2((leaf_a, leaf_b_tampered))
    assert root != tampered_root
    assert harvest.compute_record_leaf_v2(leaf_b) != harvest.compute_record_leaf_v2(leaf_b_tampered)


def test_t_w019_001_cogops_four_axes_and_claim_hygiene() -> None:
    """The exploit catalog names the fixtures. It does not keep four axes or refuse them."""
    cogops = _load(
        "w019_four_e",
        MOSCOW / "cogops" / "anomalon_main" / "domain" / "four_e_cognition.py",
    )
    names = {pattern.name for pattern in cogops.CANONICAL_EXPLOIT_PATTERNS}
    assert "False Urgency Syllogism" in names
    assert "Bengalsky Sycophancy Trap" in names
    assert not hasattr(cogops, "check_claim_hygiene")
    pytest.fail(
        "no cogops function keeps prompt, packet, stage, and mode separate "
        "or refuses a sycophancy, false-urgency, or echo-chamber fixture"
    )
