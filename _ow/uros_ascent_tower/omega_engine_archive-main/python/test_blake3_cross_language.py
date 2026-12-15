"""Official BLAKE3 vectors + Omega shape/packet goldens (pure Python path)."""

from __future__ import annotations

import json
from pathlib import Path

from omega_hashes import BLAKE3_BACKEND, Blake3Hasher, blake3_hex
from omega_hashes.pure_python import pure_blake3_hex
from omega_prompt_packets import CarrierKind, PromptPacketCore

# parents[2] resolves to omega_engine_py/, which made every path below point at
# omega_engine_py/omega_engine/conformance/... and never existed. parents[3] is
# the repo root. (STORY-000-007)
REPO = Path(__file__).resolve().parents[3]
VECTORS = REPO / "omega_engine" / "omega_conformance" / "cross_language" / "v1"
OFFICIAL = VECTORS / "blake3_official_test_vectors.json"

# Number of official BLAKE3 vectors the fixture is expected to carry. Pinned so
# that truncating the fixture is a test failure rather than silent coverage loss.
EXPECTED_OFFICIAL_CASES = 35
OMEGA = VECTORS / "omega_packet_vectors.json"


def test_backend_is_native_not_pypi() -> None:
    assert BLAKE3_BACKEND in {"pure_python", "c_extension"}
    # Ensure PyPI blake3 (PyO3) is not required

    # Allowed to be missing; if present we still must not depend on it for our API
    assert blake3_hex(b"") == pure_blake3_hex(b"")


def test_official_empty_and_abc() -> None:
    data = json.loads(OMEGA.read_text(encoding="utf-8"))
    assert blake3_hex(b"") == data["official_empty"]
    assert blake3_hex(b"abc") == data["official_abc"]
    assert pure_blake3_hex(b"") == data["official_empty"]


def test_official_vector_file_all_cases() -> None:
    """Every official BLAKE3 vector in the fixture must be checked, not "at least one".

    Rewritten under STORY-000-007. The prior version could pass while verifying
    NOTHING, three separate ways:
      1. `if not OFFICIAL.exists(): return` silently passed when the file was
         missing -- which it always was, because REPO used parents[2];
      2. `cases[:20]` capped coverage at 20 of the 35 vectors present;
      3. `continue` skipped any case whose schema did not match, and the closing
         `assert checked >= 1` then passed on a single surviving vector.
    Together those let this gate degrade to zero coverage and stay green. It is
    the only mechanism that can prove Rust/Python hashing agreement, so it now
    asserts EXACT coverage and fails loudly on absence.
    """
    assert OFFICIAL.exists(), (
        f"official vector file missing at {OFFICIAL} -- this gate cannot be skipped"
    )
    doc = json.loads(OFFICIAL.read_text(encoding="utf-8"))
    cases = doc.get("cases") or doc.get("test_vectors") or []
    # Pinned count. `checked == len(cases)` alone is NOT sufficient: truncating the
    # fixture shrinks both sides and would still pass. Pinning the expected number
    # makes fixture truncation a failure. Raise deliberately when vectors are added.
    assert len(cases) == EXPECTED_OFFICIAL_CASES, (
        f"fixture declares {len(cases)} vectors, expected {EXPECTED_OFFICIAL_CASES}; "
        "if vectors were intentionally added or removed, update the constant"
    )

    # Input of length N is bytes([i % 251 for i in range(N)]) per the BLAKE3 spec.
    checked = 0
    for index, case in enumerate(cases):
        n = case.get("input_len")
        expected = case.get("hash") or case.get("hash_out")
        # A case we cannot parse is a FAILURE, not something to skip past.
        assert n is not None, f"case {index} has no input_len: {case!r}"
        assert expected, f"case {index} has no hash: {case!r}"
        data = bytes((i % 251) for i in range(int(n)))
        got = blake3_hex(data)
        # Official vectors carry extended XOF output; compare the first 64 hex.
        assert got == expected[:64], f"case {index} (len={n}) mismatch"
        checked += 1

    # EXACT coverage: every declared case was verified. Not a floor.
    assert checked == len(cases), f"checked {checked} of {len(cases)} declared vectors"


def test_incremental_matches_oneshot() -> None:
    payload = b"chunk-boundary-" + b"x" * 2000
    h = Blake3Hasher()
    for i in range(0, len(payload), 100):
        h.update(payload[i : i + 100])
    assert h.hexdigest() == blake3_hex(payload)


def test_shape_id_and_packet_id_goldens() -> None:
    data = json.loads(OMEGA.read_text(encoding="utf-8"))
    for row in data["shape_id_goldens"]:
        core = PromptPacketCore.from_raw(row["raw"], CarrierKind.USER_PROMPT)
        assert core.shape_id.hex_digest == row["shape_id"], repr(row["raw"][:40])
        if "packet_id_user_prompt" in row:
            assert core.packet_id.hex_digest == row["packet_id_user_prompt"]


def test_omega_cases_deterministic() -> None:
    data = json.loads(OMEGA.read_text(encoding="utf-8"))
    for case in data["omega_cases"]:
        if "input" in case:
            raw = case["input"]
        else:
            rep = case["input_repeat"]
            raw = rep["char"] * int(rep["count"])
        a = blake3_hex(raw.encode("utf-8") if isinstance(raw, str) else raw)
        b = pure_blake3_hex(raw.encode("utf-8") if isinstance(raw, str) else raw)
        assert a == b
        core1 = PromptPacketCore.from_raw(
            raw if isinstance(raw, str) else raw.decode("utf-8", "replace")
        )
        core2 = PromptPacketCore.from_raw(
            raw if isinstance(raw, str) else raw.decode("utf-8", "replace")
        )
        assert core1.shape_id == core2.shape_id
        assert core1.packet_id == core2.packet_id
