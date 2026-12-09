"""The alpha_engine crate's embedded receipt stays byte-identical to the harness receipt.

``crosscheck.rs::rust_receipt_matches_python_byte_for_byte`` compares the Rust
output with the crate's own copy of the receipt. Nothing tied that copy to the
Python harness receipt it was taken from; this test does. It is retired with
the harness (ticket ANOM-INT-054), after which the crate copy is the only one.
"""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HARNESS_RECEIPT = (
    ROOT
    / "anomalon/omega_engine/ppo"
    / "architecture_review"
    / "099_project_anomalon"
    / "000_the_alpha_engine_replayable_harness"
    / "evidence"
    / "alpha_engine_receipt.json"
)
CRATE = ROOT / "omega_engine" / "crates_rs" / "alpha_engine"
CRATE_RECEIPTS = (
    CRATE / "evidence" / "alpha_engine_receipt.json",
    CRATE / "src" / "receipts" / "alpha_engine_receipt.json",
)


def _normalized(path: Path) -> bytes:
    # crosscheck.rs normalizes CRLF the same way before comparing.
    return path.read_bytes().replace(b"\r\n", b"\n")


def test_crate_receipt_equals_harness_receipt() -> None:
    present = [path for path in CRATE_RECEIPTS if path.is_file()]
    assert len(present) == 1, f"expected exactly one crate receipt, found {present}"
    assert _normalized(present[0]) == _normalized(HARNESS_RECEIPT)
