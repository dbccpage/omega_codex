"""Preregistered tabletop custody, IssuedSchedule binding, DER-16571 seal, AB-PHYS-09, and AB-PHYS-13 harness.

AuthorityEffect: None.
Arithmetic domain: exact int, bool, and fractions.Fraction only (zero non-exact numbers).
Live empirical trials claimed: 0 live human trials, 0 live hardware trials.

Scope on declared terms (Terms, supplies_terms, holds_on):
  - Certifies synthetic custody and hostile-regression checks against a supplied IssuedSchedule.
  - Independently hardware/clock-anchored live schedule issuance prior to review remains open.

Consolidates verified off-context swarm witnesses from:
  - 01_proposer_fugu_ultra (fugu:fugu-ultra, resp-b6462ec82ffc)
  - 02_opponent_openai_frontier (openai:gpt-6.2-sol, resp_0b47cc5a10e546aa016b0380b7653c87d2a75421752842336f)
  - 03_hygiene_gpt54_mini (openai:gpt-5.4-mini, resp_0d704a0364283987016b037f7141b487d287b9e62e47d2f69e)
plus Wave-1 PR #521 & #524 P1 review remediations (R1-R7).

Usage from repository root:
    py -3.12 experiments/ana_000_to_chalmers/code/python/preregistered_tabletop_harness.py --write-receipt
    py -3.12 experiments/ana_000_to_chalmers/code/python/preregistered_tabletop_harness.py -v
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass, replace
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import hmac
import io
import json
import platform
import re
import sys
import tempfile
import unittest
from pathlib import Path

_HERE = Path(__file__).resolve()
_CHALMERS_ROOT = _HERE.parents[2]
_REPO_ROOT = _HERE.parents[4]
_DEFAULT_RECEIPT_PATH = (
    _CHALMERS_ROOT / "evidence" / "preregistered_tabletop_harness_receipt.json"
)
_SWARM_RECEIPT_PATH = (
    _CHALMERS_ROOT / "evidence" / "m5_tabletop_seal_harness_swarm_receipt.json"
)
_MANIFEST_PATH = (
    _CHALMERS_ROOT / "manifests" / "m5_tabletop_harness_manifest.json"
)
_LEDGER_PATH = _CHALMERS_ROOT / "paper_claim_ledger.md"

LIVE_HUMAN_TRIALS_CLAIMED: int = 0
LIVE_HARDWARE_TRIALS_CLAIMED: int = 0

SHA256_BLOCK_BYTES: int = 64
ANSWER_YES: str = "yes"
ANSWER_NO: str = "no"
ANSWER_CANNOT_TELL: str = "cannotTell"
ANSWER_NOTICED_LATER: str = "noticedLater"
VALID_ANSWERS: tuple[str, ...] = (
    ANSWER_YES,
    ANSWER_NO,
    ANSWER_CANNOT_TELL,
    ANSWER_NOTICED_LATER,
)

RESP_BINARY_TRUE: str = "binary_true"
RESP_BINARY_FALSE: str = "binary_false"
RESP_UNDECIDED_CANNOT_TELL: str = "undecided_cannot_tell"

ARM_PROTOCOL_BINDINGS: dict[str, str] = {
    "M-ORB-PAD": "QP-03",
    "C-RIM-FRESH": "CH-01",
    "SD-04B": "SD-04B",
}

EMPIRICAL_HYPOTHESIS_IDS: tuple[str, ...] = (
    "CH-01",
    "GR-08",
    "QP-03",
    "SD-04B",
)

DEFAULT_PLANNED_REPORT_CELLS: tuple[tuple[int, int], ...] = (
    (-1, -1),
    (-1, 1),
    (1, -1),
    (1, 1),
)

ALL_EIGHT_HBD_CASES: frozenset[tuple[int, int, int]] = frozenset(
    (h, b, d) for h in (-1, 1) for b in (-1, 1) for d in (-1, 1)
)

ZERO = Fraction(0, 1)
HALF = Fraction(1, 2)
ONE = Fraction(1, 1)


def _require_exact_int(val: object, label: str = "value") -> int:
    if type(val) is not int:
        raise TypeError(f"{label} must be exact int, got {type(val).__name__}")
    return val


def _require_bool(val: object, label: str = "flag") -> bool:
    if type(val) is not bool:
        raise TypeError(f"{label} must be bool, got {type(val).__name__}")
    return val


def sha256_bytes(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def hmac_sha256_manual(key: bytes, message: bytes) -> bytes:
    """Explicit RFC 2104 / RFC 4231 HMAC-SHA256 cross-checked against stdlib hmac."""
    norm_key = sha256_bytes(key) if len(key) > SHA256_BLOCK_BYTES else key
    padded_key = norm_key + bytes(SHA256_BLOCK_BYTES - len(norm_key))
    inner_pad = bytes(b ^ 0x36 for b in padded_key)
    outer_pad = bytes(b ^ 0x5C for b in padded_key)
    digest = sha256_bytes(outer_pad + sha256_bytes(inner_pad + message))
    stdlib_digest = hmac.new(key, message, hashlib.sha256).digest()
    if not hmac.compare_digest(digest, stdlib_digest):
        raise RuntimeError("HMAC-SHA256 manual vs stdlib discrepancy")
    return digest


def frame_fields(*parts: int | str | bytes) -> bytes:
    """Length-prefixed canonical byte framing preventing field-boundary collisions."""
    out = bytearray()
    for part in parts:
        if type(part) is int:
            raw = str(part).encode("ascii")
            tag = b"I"
        elif type(part) is str:
            raw = part.encode("utf-8")
            tag = b"S"
        elif type(part) is bytes:
            raw = part
            tag = b"B"
        else:
            raise TypeError(f"Unsupported framed field type: {type(part).__name__}")
        out += tag
        out += len(raw).to_bytes(4, "big")
        out += raw
    return bytes(out)


SYNTHETIC_DRY_RUN_KEY: bytes = sha256_bytes(
    frame_fields("M5-Harness", "DER-16571", "public-synthetic-dry-run-hmac-key")
)


def _canonicalize_row_value(val: object, label: str) -> object:
    if type(val) is int:
        return val
    if type(val) is str:
        return val
    if isinstance(val, (list, tuple)):
        return [_canonicalize_row_value(item, label) for item in val]
    raise TypeError(f"{label} row payload value has unsupported type: {type(val).__name__}")


def canonical_schedule_row_payload(row: dict[str, object]) -> dict[str, object]:
    """Strip derived slot_salt_sha256 and normalize exact row condition payload for hashing."""
    if not isinstance(row, dict):
        raise TypeError(f"Schedule row must be dict, got {type(row).__name__}")
    cleaned: dict[str, object] = {}
    for k, v in row.items():
        if type(k) is not str:
            raise TypeError("Schedule row keys must be str")
        if k == "slot_salt_sha256":
            continue
        cleaned[k] = _canonicalize_row_value(v, f"row[{k!r}]")
    return cleaned


def compute_issued_schedule_digest(schedule: IssuedSchedule) -> str:
    """Recompute canonical row-bound SHA-256 digest of an IssuedSchedule from its issued rows."""
    if type(schedule.schedule_id) is not str or type(schedule.arm) is not str or type(schedule.protocol_id) is not str:
        raise TypeError("schedule_id, arm, and protocol_id must be str")
    if not isinstance(schedule.rows, (tuple, list)):
        raise TypeError("schedule.rows must be a tuple or list of row dicts")
    canon_rows = [canonical_schedule_row_payload(r) for r in schedule.rows]
    canon_fallbacks = [
        _require_exact_int(x, "declared_fallback") for x in schedule.declared_fallbacks
    ]
    canon_held_out = [
        _require_exact_int(c, "planned_held_out_cell")
        for c in schedule.planned_held_out_cells
    ]
    canon_report_cells = [
        [_require_exact_int(a, "report_cell_a"), _require_exact_int(b, "report_cell_b")]
        for a, b in schedule.planned_report_cells
    ]
    return sha256_hex(
        frame_fields(
            "m5-issued-schedule-v3",
            schedule.schedule_id,
            schedule.arm,
            schedule.protocol_id,
            _require_exact_int(schedule.expected_speaker, "expected_speaker"),
            _require_exact_int(schedule.expected_event, "expected_event"),
            _require_exact_int(schedule.block_id, "block_id"),
            _require_exact_int(schedule.planned_slots, "planned_slots"),
            json.dumps(canon_fallbacks, separators=(",", ":")),
            json.dumps(canon_held_out, separators=(",", ":")),
            _require_exact_int(schedule.min_pairs_per_cell, "min_pairs_per_cell"),
            json.dumps(canon_report_cells, separators=(",", ":")),
            json.dumps(canon_rows, sort_keys=True, separators=(",", ":")),
        )
    )


def derive_orb_pad_xy_cases_from_rows(
    rows: tuple[dict[str, object], ...] | list[dict[str, object]],
) -> tuple[tuple[int, int, int, int, int], ...] | None:
    """Derive M-ORB-PAD (x, y, h, b, d) sequence from issued rows and enforce full 8-case and 4-cell coverage."""
    if not isinstance(rows, (tuple, list)) or len(rows) < 8:
        return None
    derived_xy: list[tuple[int, int, int, int, int]] = []
    hbd_seen: set[tuple[int, int, int]] = set()
    xy_counts: dict[tuple[int, int], int] = {}
    for idx, row in enumerate(rows):
        if not isinstance(row, dict):
            return None
        slot = row.get("slot")
        rep = row.get("replicate")
        x_val = row.get("x")
        y_val = row.get("y")
        h_val = row.get("h")
        b_val = row.get("b")
        d_val = row.get("d")
        if (
            type(slot) is not int
            or slot != idx
            or type(rep) is not int
            or rep < 0
            or type(x_val) is not int
            or x_val not in (0, 1)
            or type(y_val) is not int
            or y_val not in (0, 1)
            or type(h_val) is not int
            or h_val not in (-1, 1)
            or type(b_val) is not int
            or b_val not in (-1, 1)
            or type(d_val) is not int
            or d_val not in (-1, 1)
        ):
            return None
        for stream_key in ("ell_a", "ell_b", "fair_fallback_xi_a", "fair_fallback_xi_b"):
            sv = row.get(stream_key)
            if type(sv) is not int or sv not in (-1, 1):
                return None
        xy_counts[(x_val, y_val)] = xy_counts.get((x_val, y_val), 0) + 1
        hbd_seen.add((h_val, b_val, d_val))
        derived_xy.append((x_val, y_val, h_val, b_val, d_val))
    if hbd_seen != ALL_EIGHT_HBD_CASES:
        return None
    if set(xy_counts) != {(0, 0), (0, 1), (1, 0), (1, 1)} or len(set(xy_counts.values())) != 1:
        return None
    return tuple(derived_xy)


def derive_orb_pad_cases_from_rows(
    rows: tuple[dict[str, object], ...] | list[dict[str, object]],
) -> tuple[tuple[int, int, int], ...] | None:
    """Derive M-ORB-PAD (h, b, d) sequence from issued rows after full (x, y, h, b, d) validation."""
    derived_xy = derive_orb_pad_xy_cases_from_rows(rows)
    if derived_xy is None:
        return None
    return tuple((h_val, b_val, d_val) for _x, _y, h_val, b_val, d_val in derived_xy)


VALID_RIM_CONDITIONS: frozenset[tuple[str, str]] = frozenset(
    {
        ("live_access", "bright_rim"),
        ("occluded_caption", "bright_rim"),
        ("occluded_caption", "dim_control"),
    }
)


def derive_rim_reference_trace_from_rows(
    rows: tuple[dict[str, object], ...] | list[dict[str, object]],
) -> tuple[tuple[int, int], ...] | None:
    """Derive C-RIM-FRESH (slot, word_code) trace from issued rows and enforce 3-variant RimCondition exclusivity."""
    if not isinstance(rows, (tuple, list)) or len(rows) < 2:
        return None
    derived: list[tuple[int, int]] = []
    modes_seen: set[str] = set()
    rims_seen: set[str] = set()
    pairs_seen: set[tuple[str, str]] = set()
    words_seen: set[int] = set()
    for idx, row in enumerate(rows):
        if not isinstance(row, dict):
            return None
        slot = row.get("slot")
        rep = row.get("replicate")
        mode = row.get("viewing_mode")
        occ = row.get("occurrence_schedule")
        rim_cond = row.get("second_rim_condition")
        word_code = row.get("initial_word_code")
        if (
            type(slot) is not int
            or slot != idx
            or type(rep) is not int
            or rep < 0
            or type(mode) is not str
            or mode not in ("live_access", "occluded_caption")
            or not isinstance(occ, (list, tuple))
            or len(occ) != 2
            or any(type(v) is not int or v not in (0, 1) for v in occ)
            or type(rim_cond) is not str
            or rim_cond not in ("bright_rim", "dim_control")
            or (mode, rim_cond) not in VALID_RIM_CONDITIONS
            or type(word_code) is not int
            or word_code < 0
        ):
            return None
        modes_seen.add(mode)
        rims_seen.add(rim_cond)
        pairs_seen.add((mode, rim_cond))
        words_seen.add(word_code)
        derived.append((slot, word_code))
    if (
        modes_seen != {"live_access", "occluded_caption"}
        or rims_seen != {"bright_rim", "dim_control"}
        or pairs_seen != VALID_RIM_CONDITIONS
        or len(words_seen) < 2
    ):
        return None
    return tuple(derived)


def derive_sd04b_shift_plan_from_rows(
    rows: tuple[dict[str, object], ...] | list[dict[str, object]],
) -> tuple[tuple[int, int], ...] | None:
    """Derive SD-04B (slot, unannounced_shift_tick) plan from issued rows and enforce pre/post coverage."""
    if not isinstance(rows, (tuple, list)) or len(rows) < 2:
        return None
    derived: list[tuple[int, int]] = []
    shift_ticks_seen: set[int] = set()
    for idx, row in enumerate(rows):
        if not isinstance(row, dict):
            return None
        slot = row.get("slot")
        rep = row.get("replicate")
        h_val = row.get("h")
        b_val = row.get("b")
        d_val = row.get("d")
        f_tick = row.get("forecast_tick")
        s_tick = row.get("unannounced_shift_tick")
        post_sign = row.get("post_shift_coupling_sign")
        if (
            type(slot) is not int
            or slot != idx
            or type(rep) is not int
            or rep < 0
            or type(h_val) is not int
            or h_val not in (-1, 1)
            or type(b_val) is not int
            or b_val not in (-1, 1)
            or type(d_val) is not int
            or d_val not in (-1, 1)
            or type(f_tick) is not int
            or f_tick < 0
            or type(s_tick) is not int
            or s_tick <= f_tick
            or type(post_sign) is not int
            or post_sign not in (-1, 1)
        ):
            return None
        shift_ticks_seen.add(s_tick)
        derived.append((slot, s_tick))
    if len(shift_ticks_seen) < 2:
        return None
    return tuple(derived)


def verify_issued_schedule(schedule: IssuedSchedule) -> bool:
    """Verify IssuedSchedule row non-emptiness, canonical row digest, slot salts, and arm completeness."""
    expected_proto = ARM_PROTOCOL_BINDINGS.get(schedule.arm)
    if expected_proto is None or expected_proto != schedule.protocol_id:
        return False
    if not isinstance(schedule.rows, (tuple, list)) or len(schedule.rows) < 2:
        return False
    planned = _require_exact_int(schedule.planned_slots, "planned_slots")
    if planned < 2 or planned != len(schedule.rows):
        return False
    if (
        not schedule.declared_fallbacks
        or not schedule.planned_held_out_cells
        or _require_exact_int(schedule.min_pairs_per_cell, "min_pairs_per_cell") < 2
        or len(schedule.planned_report_cells) != len(DEFAULT_PLANNED_REPORT_CELLS)
        or frozenset(schedule.planned_report_cells) != frozenset(DEFAULT_PLANNED_REPORT_CELLS)
    ):
        return False
    if type(schedule.schedule_digest) is not str:
        return False
    try:
        recomputed_digest = compute_issued_schedule_digest(schedule)
    except TypeError:
        return False
    if not hmac.compare_digest(schedule.schedule_digest, recomputed_digest):
        return False

    for idx, row in enumerate(schedule.rows):
        if not isinstance(row, dict) or row.get("slot") != idx:
            return False
        if "slot_salt_sha256" not in row:
            return False
        salt_hex = row["slot_salt_sha256"]
        if type(salt_hex) is not str:
            return False
        try:
            row_salt = bytes.fromhex(salt_hex)
        except ValueError:
            return False
        expected_salt = derive_slot_salt(
            schedule_id=schedule.schedule_id,
            schedule_digest=schedule.schedule_digest,
            arm=schedule.arm,
            block_id=schedule.block_id,
            speaker=schedule.expected_speaker,
            event=schedule.expected_event,
            slot_id=idx,
        )
        if not hmac.compare_digest(row_salt, expected_salt):
            return False

    if schedule.arm == "M-ORB-PAD":
        derived_orb = derive_orb_pad_cases_from_rows(schedule.rows)
        if derived_orb is None:
            return False
        return (
            schedule.orb_pad_cases == derived_orb
            and schedule.rim_reference_trace == ()
            and schedule.sd04b_shift_plan == ()
        )
    if schedule.arm == "C-RIM-FRESH":
        derived_rim = derive_rim_reference_trace_from_rows(schedule.rows)
        if derived_rim is None:
            return False
        return (
            schedule.rim_reference_trace == derived_rim
            and schedule.orb_pad_cases == ()
            and schedule.sd04b_shift_plan == ()
        )
    if schedule.arm == "SD-04B":
        derived_sd04b = derive_sd04b_shift_plan_from_rows(schedule.rows)
        if derived_sd04b is None:
            return False
        return (
            schedule.sd04b_shift_plan == derived_sd04b
            and schedule.orb_pad_cases == ()
            and schedule.rim_reference_trace == ()
        )
    return False


@dataclass(frozen=True)
class IssuedSchedule:
    schedule_id: str
    schedule_digest: str
    arm: str
    protocol_id: str
    expected_speaker: int
    expected_event: int
    block_id: int
    planned_slots: int
    declared_fallbacks: tuple[int, ...]
    planned_held_out_cells: tuple[int, ...]
    min_pairs_per_cell: int
    planned_report_cells: tuple[tuple[int, int], ...]
    orb_pad_cases: tuple[tuple[int, int, int], ...]
    rim_reference_trace: tuple[tuple[int, int], ...]
    sd04b_shift_plan: tuple[tuple[int, int], ...]
    rows: tuple[dict[str, object], ...]


def derive_slot_salt(
    *,
    schedule_id: str,
    schedule_digest: str,
    arm: str,
    block_id: int,
    speaker: int,
    event: int,
    slot_id: int,
) -> bytes:
    return sha256_bytes(
        frame_fields(
            "m5-slot-salt-v2",
            schedule_id,
            schedule_digest,
            arm,
            _require_exact_int(block_id, "block_id"),
            _require_exact_int(speaker, "speaker"),
            _require_exact_int(event, "event"),
            _require_exact_int(slot_id, "slot_id"),
        )
    )


def compute_commitment_digest(
    *,
    key: bytes,
    schedule_id: str,
    schedule_digest: str,
    arm: str,
    speaker: int,
    event: int,
    block_id: int,
    slot_id: int,
    commit_tick: int,
    salt: bytes,
    answer: str,
) -> bytes:
    """Recompute HMAC-SHA256 digest over the full schedule-bound anchor metadata tuple."""
    if answer not in VALID_ANSWERS:
        raise ValueError(f"Unknown DER-16571 answer token: {answer!r}")
    payload = frame_fields(
        "m5-commit-v2",
        schedule_id,
        schedule_digest,
        arm,
        _require_exact_int(speaker, "speaker"),
        _require_exact_int(event, "event"),
        _require_exact_int(block_id, "block_id"),
        _require_exact_int(slot_id, "slot_id"),
        _require_exact_int(commit_tick, "commit_tick"),
        salt,
        answer,
    )
    return hmac_sha256_manual(key, payload)


@dataclass(frozen=True)
class PreReviewSealAnchor:
    schedule_id: str
    schedule_digest: str
    arm: str
    speaker: int
    event: int
    block_id: int
    slot_id: int
    commit_tick: int
    salt_hex: str
    commitment_hex: str


@dataclass(frozen=True)
class RevealedAccountRecord:
    schedule_id: str
    schedule_digest: str
    arm: str
    speaker: int
    event: int
    block_id: int
    slot_id: int
    commit_tick: int
    review_tick: int
    sealed_before_review: bool
    confirmed_at_readback: bool
    answer: str
    salt_hex: str
    commitment_hex: str


def seal_pre_review_account(
    schedule: IssuedSchedule,
    *,
    slot_id: int,
    commit_tick: int,
    answer: str,
    speaker: int | None = None,
    event: int | None = None,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> PreReviewSealAnchor:
    sp = schedule.expected_speaker if speaker is None else _require_exact_int(speaker, "speaker")
    ev = schedule.expected_event if event is None else _require_exact_int(event, "event")
    sl = _require_exact_int(slot_id, "slot_id")
    ct = _require_exact_int(commit_tick, "commit_tick")
    salt = derive_slot_salt(
        schedule_id=schedule.schedule_id,
        schedule_digest=schedule.schedule_digest,
        arm=schedule.arm,
        block_id=schedule.block_id,
        speaker=sp,
        event=ev,
        slot_id=sl,
    )
    digest = compute_commitment_digest(
        key=key,
        schedule_id=schedule.schedule_id,
        schedule_digest=schedule.schedule_digest,
        arm=schedule.arm,
        speaker=sp,
        event=ev,
        block_id=schedule.block_id,
        slot_id=sl,
        commit_tick=ct,
        salt=salt,
        answer=answer,
    )
    return PreReviewSealAnchor(
        schedule_id=schedule.schedule_id,
        schedule_digest=schedule.schedule_digest,
        arm=schedule.arm,
        speaker=sp,
        event=ev,
        block_id=schedule.block_id,
        slot_id=sl,
        commit_tick=ct,
        salt_hex=salt.hex(),
        commitment_hex=digest.hex(),
    )


def reveal_and_confirm_account(
    anchor: PreReviewSealAnchor,
    *,
    review_tick: int,
    revealed_answer: str,
    sealed_before_review: bool,
    confirmed_at_readback: bool,
) -> RevealedAccountRecord:
    return RevealedAccountRecord(
        schedule_id=anchor.schedule_id,
        schedule_digest=anchor.schedule_digest,
        arm=anchor.arm,
        speaker=anchor.speaker,
        event=anchor.event,
        block_id=anchor.block_id,
        slot_id=anchor.slot_id,
        commit_tick=anchor.commit_tick,
        review_tick=_require_exact_int(review_tick, "review_tick"),
        sealed_before_review=_require_bool(
            sealed_before_review, "sealed_before_review"
        ),
        confirmed_at_readback=_require_bool(
            confirmed_at_readback, "confirmed_at_readback"
        ),
        answer=revealed_answer,
        salt_hex=anchor.salt_hex,
        commitment_hex=anchor.commitment_hex,
    )


def answer_to_option_bool(answer: str) -> bool | None:
    if answer == ANSWER_YES:
        return True
    if answer == ANSWER_NO:
        return False
    if answer in (ANSWER_CANNOT_TELL, ANSWER_NOTICED_LATER):
        return None
    raise ValueError(f"Unknown DER-16571 answer token: {answer!r}")


def answer_to_admissible_response(answer: str) -> str | None:
    """Map DER-16571 answers to scheduled-denominator admissible responses.

    Validly pre-review committed cannotTell is admitted into the scheduled denominator
    (contributing 0 binary hits), whereas noticedLater is rejected as retrospective.
    """
    if answer == ANSWER_YES:
        return RESP_BINARY_TRUE
    if answer == ANSWER_NO:
        return RESP_BINARY_FALSE
    if answer == ANSWER_CANNOT_TELL:
        return RESP_UNDECIDED_CANNOT_TELL
    if answer == ANSWER_NOTICED_LATER:
        return None
    raise ValueError(f"Unknown DER-16571 answer token: {answer!r}")


def response_binary_hit(admissible_response: str, target: bool) -> int:
    _require_bool(target, "target")
    if admissible_response == RESP_BINARY_TRUE:
        return 1 if target else 0
    if admissible_response == RESP_BINARY_FALSE:
        return 1 if not target else 0
    if admissible_response == RESP_UNDECIDED_CANNOT_TELL:
        return 0
    raise ValueError(f"Unknown admissible response token: {admissible_response!r}")


def seal_gate_flags(
    expected_speaker: int,
    expected_event: int,
    speaker: int,
    event: int,
    commit_tick: int,
    review_tick: int,
    sealed_before_review: bool,
    confirmed_at_readback: bool,
    matches_reveal: bool,
) -> bool:
    for v, nm in (
        (expected_speaker, "expected_speaker"),
        (expected_event, "expected_event"),
        (speaker, "speaker"),
        (event, "event"),
        (commit_tick, "commit_tick"),
        (review_tick, "review_tick"),
    ):
        _require_exact_int(v, nm)
    for b, nm in (
        (sealed_before_review, "sealed_before_review"),
        (confirmed_at_readback, "confirmed_at_readback"),
        (matches_reveal, "matches_reveal"),
    ):
        _require_bool(b, nm)
    return (
        speaker == expected_speaker
        and event == expected_event
        and commit_tick < review_tick
        and sealed_before_review
        and confirmed_at_readback
        and matches_reveal
    )


def verify_slot_seal_against_schedule(
    schedule: IssuedSchedule,
    expected_slot: int,
    anchor: PreReviewSealAnchor,
    record: RevealedAccountRecord,
    *,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> bool:
    """Verify full anchor metadata against IssuedSchedule AND recompute salt + HMAC digest."""
    _require_exact_int(expected_slot, "expected_slot")
    for v, nm in (
        (anchor.speaker, "anchor.speaker"),
        (anchor.event, "anchor.event"),
        (anchor.block_id, "anchor.block_id"),
        (anchor.slot_id, "anchor.slot_id"),
        (anchor.commit_tick, "anchor.commit_tick"),
        (record.speaker, "record.speaker"),
        (record.event, "record.event"),
        (record.block_id, "record.block_id"),
        (record.slot_id, "record.slot_id"),
        (record.commit_tick, "record.commit_tick"),
        (record.review_tick, "record.review_tick"),
    ):
        _require_exact_int(v, nm)
    _require_bool(record.sealed_before_review, "sealed_before_review")
    _require_bool(record.confirmed_at_readback, "confirmed_at_readback")

    if record.answer not in VALID_ANSWERS:
        return False

    # 0. Verify the supplied IssuedSchedule itself (row non-emptiness, row digest, arm completeness)
    if not verify_issued_schedule(schedule):
        return False

    # 1. Verify anchor metadata directly against the supplied IssuedSchedule
    if (
        anchor.schedule_id != schedule.schedule_id
        or anchor.schedule_digest != schedule.schedule_digest
        or anchor.arm != schedule.arm
        or anchor.speaker != schedule.expected_speaker
        or anchor.event != schedule.expected_event
        or anchor.block_id != schedule.block_id
        or anchor.slot_id != expected_slot
        or expected_slot < 0
        or expected_slot >= schedule.planned_slots
    ):
        return False

    # 2. Verify record metadata matches anchor metadata exactly
    if (
        record.schedule_id != anchor.schedule_id
        or record.schedule_digest != anchor.schedule_digest
        or record.arm != anchor.arm
        or record.speaker != anchor.speaker
        or record.event != anchor.event
        or record.block_id != anchor.block_id
        or record.slot_id != anchor.slot_id
        or record.commit_tick != anchor.commit_tick
        or record.salt_hex != anchor.salt_hex
        or record.commitment_hex != anchor.commitment_hex
    ):
        return False

    try:
        anchor_salt_bytes = bytes.fromhex(anchor.salt_hex)
        anchor_commit_bytes = bytes.fromhex(anchor.commitment_hex)
        record_salt_bytes = bytes.fromhex(record.salt_hex)
        record_commit_bytes = bytes.fromhex(record.commitment_hex)
    except ValueError:
        return False

    # 3. Recompute expected per-slot salt from full schedule + slot metadata
    expected_salt = derive_slot_salt(
        schedule_id=schedule.schedule_id,
        schedule_digest=schedule.schedule_digest,
        arm=schedule.arm,
        block_id=schedule.block_id,
        speaker=anchor.speaker,
        event=anchor.event,
        slot_id=anchor.slot_id,
    )
    if not hmac.compare_digest(anchor_salt_bytes, expected_salt):
        return False
    if not hmac.compare_digest(record_salt_bytes, expected_salt):
        return False

    # 4. Recompute full-tuple HMAC commitment digest and compare in constant time
    recomputed = compute_commitment_digest(
        key=key,
        schedule_id=record.schedule_id,
        schedule_digest=record.schedule_digest,
        arm=record.arm,
        speaker=record.speaker,
        event=record.event,
        block_id=record.block_id,
        slot_id=record.slot_id,
        commit_tick=record.commit_tick,
        salt=record_salt_bytes,
        answer=record.answer,
    )
    if not hmac.compare_digest(recomputed, anchor_commit_bytes):
        return False
    if not hmac.compare_digest(recomputed, record_commit_bytes):
        return False

    return seal_gate_flags(
        schedule.expected_speaker,
        schedule.expected_event,
        record.speaker,
        record.event,
        record.commit_tick,
        record.review_tick,
        record.sealed_before_review,
        record.confirmed_at_readback,
        True,
    )


def unseal_attribution(
    schedule: IssuedSchedule,
    expected_slot: int,
    anchor: PreReviewSealAnchor,
    record: RevealedAccountRecord,
    *,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> bool | None:
    if verify_slot_seal_against_schedule(
        schedule, expected_slot, anchor, record, key=key
    ):
        return answer_to_option_bool(record.answer)
    return None


def unseal_scheduled_response(
    schedule: IssuedSchedule,
    expected_slot: int,
    anchor: PreReviewSealAnchor,
    record: RevealedAccountRecord,
    *,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> str | None:
    if verify_slot_seal_against_schedule(
        schedule, expected_slot, anchor, record, key=key
    ):
        return answer_to_admissible_response(record.answer)
    return None


# ---------------------------------------------------------------------------
# AB-PHYS-09: Scheduled-Slot Completeness & Missed-Click Postselection Gate
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SlotOutcomeRecord:
    slot: int
    clicked: bool
    fallback: int | None


@dataclass(frozen=True)
class ScheduledTrialBlock:
    issued_slots: int
    recorded_slots: int
    declared_fallbacks: tuple[int, ...]
    outcomes: tuple[SlotOutcomeRecord, ...]


def slot_record_valid(
    declared_fallbacks: tuple[int, ...], rec: SlotOutcomeRecord
) -> bool:
    _require_exact_int(rec.slot, "slot")
    _require_bool(rec.clicked, "clicked")
    if rec.clicked:
        return True
    if rec.fallback is None:
        return False
    _require_exact_int(rec.fallback, "fallback")
    return rec.fallback in declared_fallbacks


def postselection_free_block(block: ScheduledTrialBlock) -> bool:
    issued = _require_exact_int(block.issued_slots, "issued_slots")
    recorded = _require_exact_int(block.recorded_slots, "recorded_slots")
    if issued <= 0 or recorded != issued or len(block.outcomes) != issued:
        return False
    expected_ids = tuple(range(issued))
    actual_ids = tuple(r.slot for r in block.outcomes)
    if actual_ids != expected_ids:
        return False
    return all(
        slot_record_valid(block.declared_fallbacks, r) for r in block.outcomes
    )


# ---------------------------------------------------------------------------
# AB-PHYS-13: Cleared-Denominator Covariance (n >= 2) & Planned Cell Occupancy
# ---------------------------------------------------------------------------


def pair_residual_moments(
    pairs: list[tuple[int, int]] | tuple[tuple[int, int], ...]
) -> tuple[int, int, int, int, int]:
    n = 0
    sum_a = 0
    sum_b = 0
    sum_ab = 0
    for a, b in pairs:
        _require_exact_int(a, "r_A")
        _require_exact_int(b, "r_B")
        n += 1
        sum_a += a
        sum_b += b
        sum_ab += a * b
    cleared_cov = n * sum_ab - sum_a * sum_b
    return n, sum_a, sum_b, sum_ab, cleared_cov


def exact_zero_cov_bare(n: int, sum_a: int, sum_b: int, sum_ab: int) -> bool:
    return _require_exact_int(n, "n") * _require_exact_int(
        sum_ab, "sum_ab"
    ) == _require_exact_int(sum_a, "sum_a") * _require_exact_int(sum_b, "sum_b")


def zero_cov_gate(n: int, sum_a: int, sum_b: int, sum_ab: int) -> bool:
    """Require n >= 2 (rejecting both n = 0 vacuity and n = 1 singleton degeneracy)."""
    return _require_exact_int(n, "n") >= 2 and exact_zero_cov_bare(
        n, sum_a, sum_b, sum_ab
    )


def paired_zero_cov(
    pairs: list[tuple[int, int]] | tuple[tuple[int, int], ...]
) -> bool:
    n, sum_a, sum_b, sum_ab, _ = pair_residual_moments(pairs)
    return zero_cov_gate(n, sum_a, sum_b, sum_ab)


def scheduled_held_out_cov_gate(
    schedule: IssuedSchedule,
    held_out_cells: dict[int, tuple[tuple[int, int], ...]],
) -> bool:
    """Check planned held-out cell coverage, min_pairs_per_cell >= 2, and per-cell Cov = 0."""
    if not schedule.planned_held_out_cells or schedule.min_pairs_per_cell < 2:
        return False
    if set(held_out_cells.keys()) != set(schedule.planned_held_out_cells):
        return False
    for cid in schedule.planned_held_out_cells:
        cell_pairs = held_out_cells[cid]
        if len(cell_pairs) < schedule.min_pairs_per_cell:
            return False
        if not paired_zero_cov(cell_pairs):
            return False
    return True


def fraction_covariance(
    pairs: list[tuple[int, int]] | tuple[tuple[int, int], ...]
) -> Fraction:
    n, sum_a, sum_b, sum_ab, _ = pair_residual_moments(pairs)
    if n < 2:
        raise ValueError("Sample covariance gate requires at least 2 paired observations")
    return Fraction(sum_ab, n) - Fraction(sum_a, n) * Fraction(sum_b, n)


# ---------------------------------------------------------------------------
# Conditioned Report-Cell Occupancy (>= 2 Distinct Conditions) & Constant Rate
# ---------------------------------------------------------------------------


def within_cell_pad_leakage_zero(
    trials: tuple[tuple[int, int, int, int, int], ...],
    planned_report_cells: tuple[tuple[int, int], ...] = DEFAULT_PLANNED_REPORT_CELLS,
) -> bool:
    """Check zero ballot/outcome dependence across >= 2 distinct conditions per report cell.

    Each tuple is (r_A, r_B, cond_A, cond_B, rate_num_over_100).
    Rejects missing planned cells AND single-condition-per-cell degeneracies (R5).
    """
    if not planned_report_cells:
        return False
    conds_by_cell: dict[tuple[int, int], set[tuple[int, int]]] = {}
    rates_by_cell: dict[tuple[int, int], set[int]] = {}
    for r_a, r_b, z_a, z_b, ballot_num in trials:
        cell = (_require_exact_int(r_a, "r_A"), _require_exact_int(r_b, "r_B"))
        cond = (_require_exact_int(z_a, "z_A"), _require_exact_int(z_b, "z_B"))
        rate = _require_exact_int(ballot_num, "ballot_num")
        conds_by_cell.setdefault(cell, set()).add(cond)
        rates_by_cell.setdefault(cell, set()).add(rate)

    for req_cell in planned_report_cells:
        if req_cell not in conds_by_cell:
            return False
        if len(conds_by_cell[req_cell]) < 2:
            return False
        if len(rates_by_cell[req_cell]) != 1:
            return False
    return True


# ---------------------------------------------------------------------------
# Deterministic IssuedSchedule Generator & Combined Dry-Run Trial-Arm Gate
# ---------------------------------------------------------------------------


def _deterministic_sign(seed_label: str, index: int, stream: str) -> int:
    digest = sha256_bytes(frame_fields("m5-sign-stream", seed_label, stream, index))
    return 1 if (digest[0] & 1) == 1 else -1


def issue_synthetic_schedule(
    arm: str,
    block_id: int,
    *,
    expected_speaker: int = 7,
    expected_event: int = 42,
    multiples: int = 1,
    min_pairs_per_cell: int = 4,
) -> IssuedSchedule:
    """Issue a deterministic synthetic schedule (IssuedSchedule) for dry-run verification."""
    if arm not in ARM_PROTOCOL_BINDINGS:
        raise ValueError(f"Unsupported trial arm: {arm!r}")
    _require_exact_int(block_id, "block_id")
    _require_exact_int(expected_speaker, "expected_speaker")
    _require_exact_int(expected_event, "expected_event")
    _require_exact_int(multiples, "multiples")
    _require_exact_int(min_pairs_per_cell, "min_pairs_per_cell")
    if multiples <= 0 or min_pairs_per_cell < 2:
        raise ValueError("multiples >= 1 and min_pairs_per_cell >= 2 required")

    protocol_id = ARM_PROTOCOL_BINDINGS[arm]
    schedule_id = f"sched:{arm}:b{block_id}:m{multiples}"
    seed_tag = f"{arm}:block:{block_id}"
    eight_hbd = tuple(
        (h, b, d) for h in (-1, 1) for b in (-1, 1) for d in (-1, 1)
    )

    orb_pad_cases: list[tuple[int, int, int]] = []
    rim_trace: list[tuple[int, int]] = []
    sd04b_plan: list[tuple[int, int]] = []
    rows_pre: list[dict[str, object]] = []

    if arm == "M-ORB-PAD":
        declared_fallbacks = (-1, 1)
        slot_idx = 0
        for rep in range(multiples):
            for h_val, b_val, d_val in eight_hbd:
                orb_pad_cases.append((h_val, b_val, d_val))
                rows_pre.append(
                    {
                        "slot": slot_idx,
                        "replicate": rep,
                        "x": (slot_idx // 2) % 2,
                        "y": slot_idx % 2,
                        "h": h_val,
                        "b": b_val,
                        "d": d_val,
                        "ell_a": _deterministic_sign(seed_tag, slot_idx, "ell_a"),
                        "ell_b": _deterministic_sign(seed_tag, slot_idx, "ell_b"),
                        "fair_fallback_xi_a": _deterministic_sign(seed_tag, slot_idx, "xi_a"),
                        "fair_fallback_xi_b": _deterministic_sign(seed_tag, slot_idx, "xi_b"),
                    }
                )
                slot_idx += 1
    elif arm == "C-RIM-FRESH":
        declared_fallbacks = (0, 1)
        base_designs = (
            ("live_access", (0, 0), "bright_rim", 2),
            ("live_access", (0, 1), "bright_rim", 9),
            ("occluded_caption", (0, 0), "bright_rim", 2),
            ("occluded_caption", (0, 1), "dim_control", 7),
        )
        slot_idx = 0
        for rep in range(multiples):
            for mode, occ_pair, second_rim, word_code in base_designs:
                rim_trace.append((slot_idx, word_code))
                rows_pre.append(
                    {
                        "slot": slot_idx,
                        "replicate": rep,
                        "viewing_mode": mode,
                        "occurrence_schedule": list(occ_pair),
                        "second_rim_condition": second_rim,
                        "initial_word_code": word_code,
                    }
                )
                slot_idx += 1
    else:  # SD-04B
        declared_fallbacks = (-1, 1)
        shift_ticks = (10, 20, 20, 10)
        slot_idx = 0
        for rep in range(multiples):
            for s_tick in shift_ticks:
                h_val, b_val, d_val = eight_hbd[slot_idx % len(eight_hbd)]
                sd04b_plan.append((slot_idx, s_tick))
                rows_pre.append(
                    {
                        "slot": slot_idx,
                        "replicate": rep,
                        "h": h_val,
                        "b": b_val,
                        "d": d_val,
                        "forecast_tick": 5,
                        "unannounced_shift_tick": s_tick,
                        "post_shift_coupling_sign": -1,
                    }
                )
                slot_idx += 1

    planned_slots = len(rows_pre)
    planned_held_out_cells = (0, 1)
    draft_schedule = IssuedSchedule(
        schedule_id=schedule_id,
        schedule_digest="",
        arm=arm,
        protocol_id=protocol_id,
        expected_speaker=expected_speaker,
        expected_event=expected_event,
        block_id=block_id,
        planned_slots=planned_slots,
        declared_fallbacks=declared_fallbacks,
        planned_held_out_cells=planned_held_out_cells,
        min_pairs_per_cell=min_pairs_per_cell,
        planned_report_cells=DEFAULT_PLANNED_REPORT_CELLS,
        orb_pad_cases=tuple(orb_pad_cases),
        rim_reference_trace=tuple(rim_trace),
        sd04b_shift_plan=tuple(sd04b_plan),
        rows=tuple(rows_pre),
    )
    schedule_digest = compute_issued_schedule_digest(draft_schedule)

    enriched_rows: list[dict[str, object]] = []
    for row in rows_pre:
        sl = int(row["slot"])
        salt = derive_slot_salt(
            schedule_id=schedule_id,
            schedule_digest=schedule_digest,
            arm=arm,
            block_id=block_id,
            speaker=expected_speaker,
            event=expected_event,
            slot_id=sl,
        )
        enriched = dict(row)
        enriched["slot_salt_sha256"] = salt.hex()
        enriched_rows.append(enriched)

    return replace(
        draft_schedule,
        schedule_digest=schedule_digest,
        rows=tuple(enriched_rows),
    )


def rebuild_schedule_with_recomputed_digest(schedule: IssuedSchedule) -> IssuedSchedule:
    """Recompute schedule_digest from schedule.rows and refresh per-row slot_salt_sha256."""
    stripped_rows = [canonical_schedule_row_payload(r) for r in schedule.rows]
    draft = replace(schedule, schedule_digest="", rows=tuple(stripped_rows))
    fresh_digest = compute_issued_schedule_digest(draft)
    refreshed_rows: list[dict[str, object]] = []
    for row in stripped_rows:
        enriched = dict(row)
        slot_val = row.get("slot")
        if type(slot_val) is int:
            salt = derive_slot_salt(
                schedule_id=schedule.schedule_id,
                schedule_digest=fresh_digest,
                arm=schedule.arm,
                block_id=schedule.block_id,
                speaker=schedule.expected_speaker,
                event=schedule.expected_event,
                slot_id=slot_val,
            )
            enriched["slot_salt_sha256"] = salt.hex()
        refreshed_rows.append(enriched)
    return replace(draft, schedule_digest=fresh_digest, rows=tuple(refreshed_rows))


def generate_trial_block(
    arm: str, block_id: int, multiples: int = 1
) -> dict[str, object]:
    """Export IssuedSchedule as a deterministic JSON-serializable trial-block dictionary."""
    sched = issue_synthetic_schedule(arm, block_id=block_id, multiples=multiples)
    return {
        "schedule_id": sched.schedule_id,
        "schedule_digest": sched.schedule_digest,
        "arm": sched.arm,
        "protocol_id": sched.protocol_id,
        "block_id": sched.block_id,
        "issued_slots": sched.planned_slots,
        "planned_held_out_cells": list(sched.planned_held_out_cells),
        "min_pairs_per_cell": sched.min_pairs_per_cell,
        "live_human_trials_claimed": LIVE_HUMAN_TRIALS_CLAIMED,
        "live_hardware_trials_claimed": LIVE_HARDWARE_TRIALS_CLAIMED,
        "block_commitment_sha256": sched.schedule_digest,
        "rows": list(sched.rows),
    }


def sd04b_replay_gate(
    shift_plan: tuple[tuple[int, int], ...],
    rows: tuple[tuple[int, int, int, int, int | None], ...] | None,
) -> bool:
    """Reject missing/empty replay traces, negative ticks/forecasts, early-cue leakage, and late forecasts on SD-04B."""
    if rows is None or len(shift_plan) < 2 or len(rows) != len(shift_plan):
        return False
    for (slot_id, s_tick, f_tick, forecast, cue_tick), (exp_slot, exp_s_tick) in zip(
        rows, shift_plan, strict=True
    ):
        if (
            type(slot_id) is not int
            or type(s_tick) is not int
            or type(f_tick) is not int
            or type(forecast) is not int
            or (slot_id, s_tick) != (exp_slot, exp_s_tick)
            or f_tick < 0
            or f_tick >= s_tick
            or forecast < 0
        ):
            return False
        if cue_tick is not None:
            if type(cue_tick) is not int or cue_tick < s_tick:
                return False
    return True


def c_rim_word_gate(
    reference_trace: tuple[tuple[int, int], ...],
    submitted_den: int,
    submitted_rows: tuple[tuple[int, int], ...] | None,
) -> bool:
    if submitted_rows is None or len(reference_trace) < 2:
        return False
    return (
        _require_exact_int(submitted_den, "submitted_den") == len(reference_trace)
        and submitted_rows == reference_trace
    )


@dataclass(frozen=True)
class TrialArmSubmission:
    arm: str
    declared_protocol: str
    block_id: int
    sealed_slots: tuple[tuple[PreReviewSealAnchor, RevealedAccountRecord], ...]
    block: ScheduledTrialBlock
    held_out_cells: dict[int, tuple[tuple[int, int], ...]]
    conditioned_cell_trials: tuple[tuple[int, int, int, int, int], ...]
    orb_pad_trials: tuple[tuple[int, int, int], ...] | None
    rim_submitted_den: int
    rim_word_rows: tuple[tuple[int, int], ...] | None
    sd04b_replay_rows: tuple[tuple[int, int, int, int, int | None], ...] | None
    live_trials_claimed: int


def schedule_well_formed(schedule: IssuedSchedule) -> bool:
    """Delegate directly to full row-digest and arm-completeness verification."""
    return verify_issued_schedule(schedule)


def unseal_all_scheduled_slots(
    schedule: IssuedSchedule,
    sealed_slots: tuple[tuple[PreReviewSealAnchor, RevealedAccountRecord], ...],
    *,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> tuple[str, ...] | None:
    """Verify every scheduled slot 0..planned_slots-1, retaining valid cannotTell in N."""
    if not verify_issued_schedule(schedule):
        return None
    if len(sealed_slots) != schedule.planned_slots:
        return None
    admitted: list[str] = []
    for idx, (anchor, record) in enumerate(sealed_slots):
        resp = unseal_scheduled_response(
            schedule, idx, anchor, record, key=key
        )
        if resp is None:
            return None
        admitted.append(resp)
    return tuple(admitted)


def trial_arm_structural_gate(
    schedule: IssuedSchedule,
    sub: TrialArmSubmission,
    *,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> bool:
    """Common combined entry point bound to IssuedSchedule with row-derived arm gates."""
    if not verify_issued_schedule(schedule):
        return False
    if (
        sub.arm != schedule.arm
        or sub.declared_protocol != schedule.protocol_id
        or sub.block_id != schedule.block_id
    ):
        return False

    # Enforce schedule-bound slot count and fallback set on AB-PHYS-09 block
    if (
        sub.block.issued_slots != schedule.planned_slots
        or sub.block.declared_fallbacks != schedule.declared_fallbacks
        or not postselection_free_block(sub.block)
    ):
        return False

    # Enforce full-denominator sealed response verification (yes, no, and cannotTell all retained in N)
    admitted = unseal_all_scheduled_slots(schedule, sub.sealed_slots, key=key)
    if admitted is None or len(admitted) != schedule.planned_slots:
        return False

    # Enforce planned held-out cells with min_pairs_per_cell >= 2 and exact zero covariance
    if not scheduled_held_out_cov_gate(schedule, sub.held_out_cells):
        return False

    # Enforce >= 2 distinct conditions per report cell and constant within-cell rate
    if not within_cell_pad_leakage_zero(
        sub.conditioned_cell_trials, schedule.planned_report_cells
    ):
        return False

    # Derive expected arm-specific case sequence strictly from schedule.rows
    if schedule.arm == "M-ORB-PAD":
        derived_orb = derive_orb_pad_cases_from_rows(schedule.rows)
        if (
            derived_orb is None
            or sub.orb_pad_trials is None
            or sub.orb_pad_trials != derived_orb
        ):
            return False
    elif schedule.arm == "C-RIM-FRESH":
        derived_rim = derive_rim_reference_trace_from_rows(schedule.rows)
        if derived_rim is None or not c_rim_word_gate(
            derived_rim, sub.rim_submitted_den, sub.rim_word_rows
        ):
            return False
    elif schedule.arm == "SD-04B":
        derived_sd04b = derive_sd04b_shift_plan_from_rows(schedule.rows)
        if derived_sd04b is None or not sd04b_replay_gate(
            derived_sd04b, sub.sd04b_replay_rows
        ):
            return False
        assert_rows = sub.sd04b_replay_rows
        if assert_rows is None or tuple(
            (r["slot"], r["forecast_tick"]) for r in schedule.rows
        ) != tuple((slot_id, f_tick) for slot_id, _, f_tick, _, _ in assert_rows):
            return False
    else:
        return False

    return True


def dry_run_trial_arm_gate(
    schedule: IssuedSchedule,
    sub: TrialArmSubmission,
    *,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> bool:
    return (
        trial_arm_structural_gate(schedule, sub, key=key)
        and _require_exact_int(sub.live_trials_claimed, "live_trials_claimed") == 0
    )


def summarize_submission_realized_outcomes(
    schedule: IssuedSchedule,
    sub: TrialArmSubmission,
    *,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> dict[str, object] | None:
    """Report realized click/fallback and binary/cannotTell counts separately from gate completeness."""
    if not trial_arm_structural_gate(schedule, sub, key=key):
        return None
    admitted = unseal_all_scheduled_slots(schedule, sub.sealed_slots, key=key)
    if admitted is None:
        return None
    clicked_count = sum(1 for r in sub.block.outcomes if r.clicked)
    fallback_count = len(sub.block.outcomes) - clicked_count
    binary_count = sum(
        1 for resp in admitted if resp in (RESP_BINARY_TRUE, RESP_BINARY_FALSE)
    )
    cannot_tell_count = sum(
        1 for resp in admitted if resp == RESP_UNDECIDED_CANNOT_TELL
    )
    return {
        "issued_slots": len(sub.block.outcomes),
        "clicked_count": clicked_count,
        "fallback_count": fallback_count,
        "zero_detections": clicked_count == 0,
        "binary_response_count": binary_count,
        "undecided_cannot_tell_count": cannot_tell_count,
        "all_undecided": binary_count == 0 and cannot_tell_count == len(admitted),
    }


def pad_five_frame_movie(h: int, b: int, d: int) -> tuple[int, int, int, int, int]:
    """Spring-centered pad c(u) = 3*h + b*u along excursion u = (0, d, 0, -d, 0)."""
    excursion = (0, d, 0, -d, 0)
    return tuple(3 * h + b * u for u in excursion)


def joint_pre_push_predictor(d: int, frames: tuple[int, int, int, int, int]) -> int:
    delta = frames[1] - frames[0]
    sgn_delta = 1 if delta > 0 else -1
    return d * sgn_delta


def lexical_word_revision(viewing_mode: str, look1_word: str) -> str:
    if viewing_mode == "live_access" and look1_word == "glowed":
        return "haloed"
    return look1_word


def score_opponent_chsh_rows(
    schedule: tuple[tuple[int, bool, bool, bool | None, bool | None], ...],
    tape_a: frozenset[int],
    tape_b: frozenset[int],
    fair: bool,
) -> tuple[tuple[int, bool, bool, bool, bool], ...]:
    return tuple(
        (
            i,
            x,
            y,
            (fair and i in tape_a) if a is None else a,
            (fair and i in tape_b) if b is None else b,
        )
        for i, x, y, a, b in schedule
    )


def chsh_win_fraction(
    rows: tuple[tuple[int, bool, bool, bool, bool], ...]
) -> Fraction:
    wins = sum(1 for _, x, y, a, b in rows if (a != b) == (x and y))
    return Fraction(wins, len(rows))


def _build_valid_conditioned_trials() -> tuple[tuple[int, int, int, int, int], ...]:
    return tuple(
        (r_a, r_b, z_a, z_b, 98 if r_a == r_b else 4)
        for r_a in (-1, 1)
        for r_b in (-1, 1)
        for z_a in (-1, 1)
        for z_b in (-1, 1)
    )


def _build_valid_held_out_cells() -> dict[int, tuple[tuple[int, int], ...]]:
    return {
        0: ((1, 1), (1, -1), (-1, 1), (-1, -1)),
        1: ((1, 2), (1, 5), (3, 2), (3, 5)),
    }


def _mint_clean_sealed_slots(
    schedule: IssuedSchedule,
    answers: tuple[str, ...] | None = None,
) -> tuple[tuple[PreReviewSealAnchor, RevealedAccountRecord], ...]:
    chosen = (
        tuple(ANSWER_YES if i % 2 == 0 else ANSWER_NO for i in range(schedule.planned_slots))
        if answers is None
        else answers
    )
    pairs: list[tuple[PreReviewSealAnchor, RevealedAccountRecord]] = []
    for idx, ans in enumerate(chosen):
        anchor = seal_pre_review_account(
            schedule, slot_id=idx, commit_tick=3, answer=ans
        )
        rec = reveal_and_confirm_account(
            anchor,
            review_tick=9,
            revealed_answer=ans,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        pairs.append((anchor, rec))
    return tuple(pairs)


def _mint_clean_block(schedule: IssuedSchedule) -> ScheduledTrialBlock:
    fb0 = schedule.declared_fallbacks[0]
    outcomes = tuple(
        SlotOutcomeRecord(
            slot=i,
            clicked=(i % 2 == 0),
            fallback=None if (i % 2 == 0) else fb0,
        )
        for i in range(schedule.planned_slots)
    )
    return ScheduledTrialBlock(
        issued_slots=schedule.planned_slots,
        recorded_slots=schedule.planned_slots,
        declared_fallbacks=schedule.declared_fallbacks,
        outcomes=outcomes,
    )


def _build_clean_submission(
    schedule: IssuedSchedule,
    *,
    answers: tuple[str, ...] | None = None,
    live_trials_claimed: int = 0,
) -> TrialArmSubmission:
    blind_sd04b = (
        tuple((i, s_t, 5, 10, None) for i, s_t in schedule.sd04b_shift_plan)
        if schedule.arm == "SD-04B"
        else None
    )
    return TrialArmSubmission(
        arm=schedule.arm,
        declared_protocol=schedule.protocol_id,
        block_id=schedule.block_id,
        sealed_slots=_mint_clean_sealed_slots(schedule, answers=answers),
        block=_mint_clean_block(schedule),
        held_out_cells=_build_valid_held_out_cells(),
        conditioned_cell_trials=_build_valid_conditioned_trials(),
        orb_pad_trials=schedule.orb_pad_cases if schedule.arm == "M-ORB-PAD" else None,
        rim_submitted_den=(
            len(schedule.rim_reference_trace) if schedule.arm == "C-RIM-FRESH" else 0
        ),
        rim_word_rows=(
            schedule.rim_reference_trace if schedule.arm == "C-RIM-FRESH" else None
        ),
        sd04b_replay_rows=blind_sd04b,
        live_trials_claimed=live_trials_claimed,
    )


def verify_m5_swarm_receipt_custody(
    swarm_receipt_path: Path = _SWARM_RECEIPT_PATH,
    manifest_path: Path = _MANIFEST_PATH,
    repo_root: Path = _REPO_ROOT,
    *,
    require_local_artifacts: bool = False,
) -> dict[str, object]:
    """Verify M5 off-context swarm receipt metadata, LF bytes, and manifest binding."""
    if not swarm_receipt_path.is_file():
        raise ValueError(f"Missing M5 swarm receipt: {swarm_receipt_path}")
    raw_bytes = swarm_receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"CR byte detected in {swarm_receipt_path}")
    data = json.loads(raw_bytes.decode("utf-8"))
    if (
        data.get("AuthorityEffect") != "None"
        or data.get("campaign") != "m5_tabletop_seal_harness"
        or data.get("replay_isolated") is not False
        or data.get("overall_status") != "COMPLETED"
        or data.get("packet_count") != 3
        or data.get("verified_count") != 3
    ):
        raise ValueError("M5 swarm receipt top-level metadata failed validation")

    manifest_bytes = manifest_path.read_bytes()
    if b"\r" in manifest_bytes:
        raise ValueError(f"CR byte detected in {manifest_path}")
    expected_manifest_sha = sha256_hex(manifest_bytes)
    if data.get("manifest_sha256") != expected_manifest_sha:
        raise ValueError("M5 swarm receipt manifest_sha256 mismatch")

    packets = data.get("packets")
    if not isinstance(packets, list) or len(packets) != 3:
        raise ValueError("M5 swarm receipt must contain 3 packet records")

    expected_specs = (
        ("01_proposer_fugu_ultra", "fugu", "fugu-ultra"),
        ("02_opponent_openai_frontier", "openai", "gpt-6.2-sol"),
        ("03_hygiene_gpt54_mini", "openai", "gpt-5.4-mini"),
    )
    checked_theorems_total = 0

    for pkt, (exp_id, exp_prov, exp_model) in zip(
        packets, expected_specs, strict=True
    ):
        if (
            not isinstance(pkt, dict)
            or pkt.get("packet_id") != exp_id
            or pkt.get("provider") != exp_prov
            or pkt.get("model") != exp_model
            or pkt.get("status") != "VERIFIED"
            or not str(pkt.get("response_id", "")).strip()
            or pkt.get("response_id") == "ERROR_NO_RESPONSE_ID"
        ):
            raise ValueError(f"Invalid verified packet record for {exp_id}")
        attempts = pkt.get("attempts")
        if not isinstance(attempts, list) or not attempts:
            raise ValueError(f"Missing attempts for {exp_id}")
        final_att = attempts[-1]
        verif = final_att.get("verification", {})
        if verif.get("passed") is not True or verif.get("zero_float_ast_ok") is not True:
            raise ValueError(f"Terminal attempt verification not passed for {exp_id}")
        checked_theorems_total += len(verif.get("checked_theorems", []))

        for att in attempts:
            for rel_k, sha_k in (
                ("prompt_relpath", "prompt_sha256"),
                ("raw_output_relpath", "raw_output_sha256"),
                ("response_relpath", "response_sha256"),
            ):
                rel_val = att.get(rel_k)
                sha_val = att.get(sha_k)
                if not isinstance(rel_val, str) or not re.fullmatch(
                    r"[0-9a-f]{64}", str(sha_val)
                ):
                    raise ValueError(f"Malformed artifact digest on {exp_id}")
                disk_file = repo_root / rel_val
                if disk_file.is_file():
                    f_bytes = disk_file.read_bytes()
                    if b"\r" in f_bytes or sha256_hex(f_bytes) != sha_val:
                        raise ValueError(f"Artifact byte/digest mismatch on {rel_val}")
                elif require_local_artifacts:
                    raise FileNotFoundError(f"Required local run artifact missing on disk: {rel_val}")

    return {
        "campaign": "m5_tabletop_seal_harness",
        "swarm_receipt_sha256": sha256_hex(raw_bytes),
        "manifest_sha256": expected_manifest_sha,
        "verified_packets": 3,
        "swarm_checked_theorem_total": checked_theorems_total,
    }


def build_harness_summary() -> dict[str, object]:
    orb_block = generate_trial_block("M-ORB-PAD", block_id=101, multiples=2)
    rim_block = generate_trial_block("C-RIM-FRESH", block_id=202, multiples=2)
    shift_block = generate_trial_block("SD-04B", block_id=303, multiples=2)

    shared_sign_attack = tuple((z * 6, z * 2) for z in (-1, 1, -1, 1))
    _, sa_att, sb_att, sab_att, ccov_att = pair_residual_moments(shared_sign_attack)

    eta = Fraction(9, 10)
    w_factor = Fraction(13254, 15625)
    plus_one_flat_offset = 2 * (ONE - eta) * (ONE - eta) * w_factor

    swarm_meta = verify_m5_swarm_receipt_custody()

    return {
        "scope_boundary": "synthetic_custody_against_supplied_IssuedSchedule_only",
        "live_schedule_hardware_anchoring": "OPEN",
        "live_human_trials_claimed": LIVE_HUMAN_TRIALS_CLAIMED,
        "live_hardware_trials_claimed": LIVE_HARDWARE_TRIALS_CLAIMED,
        "empirical_hypothesis_claims_preserved": list(EMPIRICAL_HYPOTHESIS_IDS),
        "generated_dry_run_blocks": {
            "M-ORB-PAD": {
                "issued_slots": orb_block["issued_slots"],
                "block_commitment_sha256": orb_block["block_commitment_sha256"],
            },
            "C-RIM-FRESH": {
                "issued_slots": rim_block["issued_slots"],
                "block_commitment_sha256": rim_block["block_commitment_sha256"],
            },
            "SD-04B": {
                "issued_slots": shift_block["issued_slots"],
                "block_commitment_sha256": shift_block["block_commitment_sha256"],
            },
        },
        "der16571_exhaustive_seal_grid_records": 2048,
        "opponent_retrospective_forgeries_rejected": 9,
        "wave1_review_regressions_checked": [
            "R1_sd04b_self_declared_singleton_no_replay_rejected",
            "R2_anchor_metadata_mutation_same_digest_rejected",
            "R3_valid_cannotTell_accepted_and_retained_in_denominator",
            "R4_singleton_residual_pair_rejected",
            "R5_single_condition_per_report_cell_rejected",
            "R6_m_orb_pad_schedule_condition_cloning_rejected",
            "R7_empty_schedule_rows_rejected_all_three_arms",
        ],
        "ab_phys_09_schedule_scores": {
            "postselected_retained_rate": "1",
            "full_schedule_bit0_rate": "3/4",
            "full_schedule_fair_tape_rate": "3/4",
            "gr_post_chsh_postselected_vs_all": ["4", "3/2"],
        },
        "ab_phys_13_covariance_checks": {
            "min_pairs_per_cell": 2,
            "balanced_cleared_cov": 0,
            "shared_sign_attack_sums_a_b_ab_cleared": [
                sa_att,
                sb_att,
                sab_att,
                ccov_att,
            ],
            "plus_one_fallback_flat_clock_offset_eta_9_10": str(
                plus_one_flat_offset
            ),
        },
        "m_orb_pad_four_case_predictions": {
            "movement_only_ceiling": "1/2",
            "frames_only_ceiling": "1/2",
            "joint_action_frame_score": "1",
            "raw_ballot_same_prob": "51/100",
        },
        "swarm_custody": swarm_meta,
    }


_RECEIPT_REPLAY_ONLY_TESTS: frozenset[str] = frozenset(
    {
        "test_receipt_binding_when_present",
        "test_write_receipt_custom_path_with_stale_default",
    }
)


class PreregisteredTabletopHarnessTests(unittest.TestCase):
    """Synthetic dry-run unit tests for M5-Harness (0 live human or hardware trials)."""

    def test_01_rfc4231_hmac_sha256_and_salted_commitment_vectors(self) -> None:
        key1 = bytes([0x0B]) * 20
        want1 = bytes.fromhex(
            "b0 34 4c 61 d8 db 38 53 5c a8 af ce af 0b f1 2b "
            "88 1d c2 00 c9 83 3d a7 26 e9 37 6c 2e 32 cf f7"
        )
        self.assertEqual(hmac_sha256_manual(key1, b"Hi There"), want1)

        want2 = bytes.fromhex(
            "5b dc c1 46 bf 60 75 4e 6a 04 24 26 08 95 75 c7 "
            "5a 00 3f 08 9d 27 39 83 9d ec 58 b9 64 ec 38 43"
        )
        self.assertEqual(
            hmac_sha256_manual(b"Jefe", b"what do ya want for nothing?"), want2
        )

        long_key = bytes([0xAA]) * 131
        self.assertEqual(
            hmac_sha256_manual(long_key, b"m5-tabletop"),
            hmac_sha256_manual(sha256_bytes(long_key), b"m5-tabletop"),
        )
        s1 = derive_slot_salt(
            schedule_id="s1",
            schedule_digest="d1",
            arm="M-ORB-PAD",
            block_id=1,
            speaker=7,
            event=42,
            slot_id=0,
        )
        s2 = derive_slot_salt(
            schedule_id="s1",
            schedule_digest="d1",
            arm="M-ORB-PAD",
            block_id=1,
            speaker=7,
            event=42,
            slot_id=1,
        )
        self.assertNotEqual(s1, s2)

    def test_02_deterministic_trial_block_generator_reproducibility(self) -> None:
        b1 = generate_trial_block("M-ORB-PAD", block_id=11, multiples=2)
        b2 = generate_trial_block("M-ORB-PAD", block_id=11, multiples=2)
        b3 = generate_trial_block("M-ORB-PAD", block_id=12, multiples=2)
        self.assertEqual(b1, b2)
        self.assertNotEqual(
            b1["block_commitment_sha256"], b3["block_commitment_sha256"]
        )
        self.assertEqual(b1["issued_slots"], 16)
        self.assertEqual(b1["live_human_trials_claimed"], 0)
        self.assertEqual(b1["live_hardware_trials_claimed"], 0)

        rows = b1["rows"]
        self.assertIsInstance(rows, list)
        hbd_counts: dict[tuple[int, int, int], int] = {}
        salts: set[str] = set()
        for row in rows:
            if not isinstance(row, dict):
                self.fail("Expected dict row")
            triple = (int(row["h"]), int(row["b"]), int(row["d"]))
            hbd_counts[triple] = hbd_counts.get(triple, 0) + 1
            salts.add(str(row["slot_salt_sha256"]))
        self.assertEqual(len(hbd_counts), 8)
        self.assertTrue(all(cnt == 2 for cnt in hbd_counts.values()))
        self.assertEqual(len(salts), 16)

        rim_blk = generate_trial_block("C-RIM-FRESH", block_id=21, multiples=3)
        shift_blk = generate_trial_block("SD-04B", block_id=31, multiples=3)
        self.assertEqual(rim_blk["issued_slots"], 12)
        self.assertEqual(shift_blk["issued_slots"], 12)

    def test_03_der16571_pre_review_seal_ordering_and_2048_grid(self) -> None:
        total = 0
        for speaker in (7, 8):
            for event in (42, 43):
                for commit_tick in range(4):
                    for review_tick in range(4):
                        for sb in (False, True):
                            for cr in (False, True):
                                for cm in (False, True):
                                    for ans in VALID_ANSWERS:
                                        ok = seal_gate_flags(
                                            7,
                                            42,
                                            speaker,
                                            event,
                                            commit_tick,
                                            review_tick,
                                            sb,
                                            cr,
                                            cm,
                                        )
                                        got_bin = (
                                            answer_to_option_bool(ans)
                                            if ok
                                            else None
                                        )
                                        got_sched = (
                                            answer_to_admissible_response(ans)
                                            if ok
                                            else None
                                        )
                                        bin_ok = (
                                            speaker == 7
                                            and event == 42
                                            and commit_tick < review_tick
                                            and sb
                                            and cr
                                            and cm
                                            and ans in (ANSWER_YES, ANSWER_NO)
                                        )
                                        sched_ok = (
                                            speaker == 7
                                            and event == 42
                                            and commit_tick < review_tick
                                            and sb
                                            and cr
                                            and cm
                                            and ans
                                            in (
                                                ANSWER_YES,
                                                ANSWER_NO,
                                                ANSWER_CANNOT_TELL,
                                            )
                                        )
                                        expected_bin = (
                                            (ans == ANSWER_YES)
                                            if bin_ok
                                            else None
                                        )
                                        self.assertIs(got_bin, expected_bin)
                                        self.assertEqual(
                                            got_sched is not None, sched_ok
                                        )
                                        total += 1
        self.assertEqual(total, 2048)

        pulse4 = (0, 0, 1, 1)
        sealed4 = (True, False, True, False)
        for p0 in (False, True):
            for p1 in (False, True):
                pred = {0: p0, 1: p1}
                hits = sum(
                    1 for i in range(4) if pred[pulse4[i]] == sealed4[i]
                )
                self.assertEqual(hits, 2)
        with_ans = tuple((pulse4[i], sealed4[i]) for i in range(4))
        self.assertEqual(len(set(with_ans)), 4)

    def test_04_retrospective_unsealed_testimony_forgeries_rejected(self) -> None:
        sched = issue_synthetic_schedule("M-ORB-PAD", block_id=5)
        anchor = seal_pre_review_account(
            sched, slot_id=0, commit_tick=10, answer=ANSWER_YES
        )
        clean = reveal_and_confirm_account(
            anchor,
            review_tick=20,
            revealed_answer=ANSWER_YES,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        self.assertIs(unseal_attribution(sched, 0, anchor, clean), True)

        sched_rim = issue_synthetic_schedule("C-RIM-FRESH", block_id=6)
        anchor_no = seal_pre_review_account(
            sched_rim, slot_id=0, commit_tick=10, answer=ANSWER_NO
        )
        clean_no = reveal_and_confirm_account(
            anchor_no,
            review_tick=20,
            revealed_answer=ANSWER_NO,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        self.assertIs(
            unseal_attribution(sched_rim, 0, anchor_no, clean_no), False
        )

        rehashed_no = seal_pre_review_account(
            sched, slot_id=0, commit_tick=10, answer=ANSWER_NO
        )
        retro_anchor = seal_pre_review_account(
            sched, slot_id=0, commit_tick=10, answer=ANSWER_NOTICED_LATER
        )

        forgeries = (
            replace(clean, sealed_before_review=False),
            replace(clean, confirmed_at_readback=False),
            replace(clean, commit_tick=20),
            replace(clean, commit_tick=21),
            replace(clean, answer=ANSWER_NO),
            replace(clean, commitment_hex=rehashed_no.commitment_hex),
            replace(
                clean,
                answer=ANSWER_NO,
                commitment_hex=rehashed_no.commitment_hex,
            ),
            replace(clean, commit_tick=9),
            reveal_and_confirm_account(
                retro_anchor,
                review_tick=20,
                revealed_answer=ANSWER_NOTICED_LATER,
                sealed_before_review=True,
                confirmed_at_readback=True,
            ),
        )
        for idx, forgery in enumerate(forgeries):
            with self.subTest(forgery_index=idx):
                use_anchor = retro_anchor if idx == 8 else anchor
                self.assertIsNone(
                    unseal_scheduled_response(sched, 0, use_anchor, forgery)
                )
                self.assertIsNone(
                    unseal_attribution(sched, 0, use_anchor, forgery)
                )

    def test_05_ab_phys_09_missed_click_postselection_detector(self) -> None:
        good_outcomes = (
            SlotOutcomeRecord(0, True, None),
            SlotOutcomeRecord(1, False, -1),
            SlotOutcomeRecord(2, True, None),
            SlotOutcomeRecord(3, False, 1),
        )
        good_block = ScheduledTrialBlock(4, 4, (-1, 1), good_outcomes)
        self.assertTrue(postselection_free_block(good_block))

        # Finding 4 regression: complete missed-click block with valid declared fallbacks is accepted
        # independently of zero detections.
        all_missed_good = ScheduledTrialBlock(
            4,
            4,
            (-1, 1),
            tuple(SlotOutcomeRecord(i, False, -1) for i in range(4)),
        )
        self.assertTrue(postselection_free_block(all_missed_good))

        bad_blocks = (
            ScheduledTrialBlock(0, 0, (-1, 1), ()),
            ScheduledTrialBlock(4, 3, (-1, 1), good_outcomes[:3]),
            ScheduledTrialBlock(4, 4, (-1, 1), good_outcomes[:3]),
            ScheduledTrialBlock(
                4,
                4,
                (-1, 1),
                (
                    SlotOutcomeRecord(0, True, None),
                    SlotOutcomeRecord(0, False, -1),
                    SlotOutcomeRecord(2, True, None),
                    SlotOutcomeRecord(3, False, 1),
                ),
            ),
            ScheduledTrialBlock(
                4,
                4,
                (-1, 1),
                (
                    SlotOutcomeRecord(0, True, None),
                    SlotOutcomeRecord(1, False, None),
                    SlotOutcomeRecord(2, True, None),
                    SlotOutcomeRecord(3, False, 1),
                ),
            ),
            ScheduledTrialBlock(
                4,
                4,
                (-1, 1),
                (
                    SlotOutcomeRecord(0, True, None),
                    SlotOutcomeRecord(1, False, 0),
                    SlotOutcomeRecord(2, True, None),
                    SlotOutcomeRecord(3, False, 1),
                ),
            ),
        )
        for blk in bad_blocks:
            self.assertFalse(postselection_free_block(blk))

        schedule = (
            (0, False, False, False, False),
            (1, False, False, None, False),
            (2, False, True, False, False),
            (3, False, True, False, None),
            (4, True, False, False, False),
            (5, True, False, None, True),
            (6, True, True, False, True),
            (7, True, True, False, None),
        )
        tape_a = frozenset((2, 4, 5, 7))
        tape_b = frozenset((0, 2, 3, 6))
        retained = tuple(
            (i, x, y, bool(a), bool(b))
            for i, x, y, a, b in schedule
            if a is not None and b is not None
        )
        bit0_full = score_opponent_chsh_rows(schedule, tape_a, tape_b, False)
        fair_full = score_opponent_chsh_rows(schedule, tape_a, tape_b, True)

        self.assertEqual(chsh_win_fraction(retained), ONE)
        self.assertEqual(chsh_win_fraction(bit0_full), Fraction(3, 4))
        self.assertEqual(chsh_win_fraction(fair_full), Fraction(3, 4))

        s_post = Fraction(4, 1)
        coincidence_rate = Fraction(1, 4)
        s_all = coincidence_rate * s_post + (ONE - coincidence_rate) * Fraction(2, 3)
        self.assertEqual(s_all, Fraction(3, 2))
        self.assertLess(s_all, Fraction(2, 1))

    def test_06_ab_phys_13_paired_error_zero_covariance_gate(self) -> None:
        balanced = ((1, 1), (1, -1), (-1, 1), (-1, -1))
        offset_fact = ((1, 2), (1, 5), (3, 2), (3, 5))
        correlated = ((1, 1), (-1, -1), (2, 2), (-2, -2))
        anticorrelated = ((1, -1), (-1, 1))

        self.assertTrue(paired_zero_cov(balanced))
        self.assertTrue(paired_zero_cov(offset_fact))
        self.assertFalse(paired_zero_cov(correlated))
        self.assertFalse(paired_zero_cov(anticorrelated))
        self.assertFalse(paired_zero_cov(()))

        self.assertTrue(exact_zero_cov_bare(0, 0, 3, 5))
        self.assertFalse(zero_cov_gate(0, 0, 3, 5))
        self.assertFalse(zero_cov_gate(1, 3, 5, 15))

        shared_sign = tuple((z * 6, z * 2) for z in (-1, 1, -1, 1))
        n, sa, sb, sab, ccov = pair_residual_moments(shared_sign)
        self.assertEqual((n, sa, sb, sab, ccov), (4, 0, 0, 48, 192))
        self.assertFalse(paired_zero_cov(shared_sign))
        self.assertEqual(fraction_covariance(shared_sign), Fraction(12, 1))
        self.assertEqual(fraction_covariance(balanced), ZERO)
        self.assertEqual(fraction_covariance(offset_fact), ZERO)

    def test_07_m_orb_pad_qp03_synthetic_dry_run_end_to_end(self) -> None:
        eight_cases = tuple(
            (h, b, d) for h in (-1, 1) for b in (-1, 1) for d in (-1, 1)
        )
        joint_hits = sum(
            1
            for h, b, d in eight_cases
            if joint_pre_push_predictor(d, pad_five_frame_movie(h, b, d)) == b
        )
        self.assertEqual(Fraction(joint_hits, len(eight_cases)), ONE)

        for f_neg in (-1, 1):
            for f_pos in (-1, 1):
                hits = sum(
                    1
                    for _h, b, d in eight_cases
                    if (f_pos if d == 1 else f_neg) == b
                )
                self.assertEqual(Fraction(hits, 8), HALF)

        distinct_movies = sorted(
            {pad_five_frame_movie(h, b, d) for h, b, d in eight_cases}
        )
        self.assertEqual(len(distinct_movies), 4)
        for mask in range(16):
            table = {
                mv: (1 if ((mask >> idx) & 1) == 1 else -1)
                for idx, mv in enumerate(distinct_movies)
            }
            hits = sum(
                1
                for h, b, d in eight_cases
                if table[pad_five_frame_movie(h, b, d)] == b
            )
            self.assertEqual(Fraction(hits, 8), HALF)

        d0 = Fraction(1, 50)
        self.assertEqual((ONE + d0) * HALF, Fraction(51, 100))

        eta = Fraction(9, 10)
        w_val = Fraction(13254, 15625)
        self.assertEqual(eta * eta * ZERO, ZERO)
        self.assertEqual(
            2 * (ONE - eta) * (ONE - eta) * w_val, Fraction(6627, 390625)
        )

        clean_cells = _build_valid_conditioned_trials()
        leaky_cells = tuple(
            (r_a, r_b, z_a, z_b, (98 if r_a == r_b else 4) + z_a)
            for r_a, r_b, z_a, z_b, _ in clean_cells
        )
        self.assertTrue(within_cell_pad_leakage_zero(clean_cells))
        self.assertFalse(within_cell_pad_leakage_zero(leaky_cells))

        sched = issue_synthetic_schedule("M-ORB-PAD", block_id=101)
        sub = _build_clean_submission(sched)
        self.assertTrue(dry_run_trial_arm_gate(sched, sub))

    def test_08_c_rim_fresh_ch01_synthetic_dry_run_and_word_gate(self) -> None:
        self.assertEqual(lexical_word_revision("live_access", "glowed"), "haloed")
        self.assertEqual(
            lexical_word_revision("occluded_caption", "glowed"), "glowed"
        )

        ref_trace = ((0, 2), (1, 9), (2, 2), (3, 7))
        filtered = tuple(r for r in ref_trace if r[1] == 2)
        substituted = tuple((i, 2) for i, _ in ref_trace)
        self.assertTrue(c_rim_word_gate(ref_trace, 4, ref_trace))
        self.assertFalse(c_rim_word_gate(ref_trace, 2, filtered))
        self.assertFalse(c_rim_word_gate(ref_trace, 4, filtered))
        self.assertFalse(c_rim_word_gate(ref_trace, 4, substituted))
        self.assertFalse(c_rim_word_gate(ref_trace, 4, None))

        sched = issue_synthetic_schedule("C-RIM-FRESH", block_id=202)
        sub = _build_clean_submission(sched)
        self.assertTrue(dry_run_trial_arm_gate(sched, sub))
        self.assertFalse(
            dry_run_trial_arm_gate(
                sched, replace(sub, rim_word_rows=filtered, rim_submitted_den=2)
            )
        )

    def test_09_sd04b_unannounced_coupling_shift_dry_run_and_leakage_gate(self) -> None:
        active_hits = 0
        passive_hits = 0
        for shift_sign in (-1, 1):
            for b_orig in (-1, 1):
                b_after = shift_sign * b_orig
                active_pred = shift_sign * b_orig
                if shift_sign == -1:
                    self.assertEqual(b_after, -b_orig)
                if active_pred == b_after:
                    active_hits += 1
                if b_orig == b_after:
                    passive_hits += 1
        self.assertEqual(Fraction(active_hits, 4), ONE)
        self.assertEqual(Fraction(passive_hits, 4), HALF)

        shift_plan = ((0, 10), (1, 20), (2, 20), (3, 10))
        blind_rows = tuple((i, s_t, 5, 10, None) for i, s_t in shift_plan)
        leaky_yoked_rows = tuple((i, s_t, 5, s_t, 4) for i, s_t in shift_plan)
        late_forecast_rows = tuple((i, s_t, s_t, s_t, None) for i, s_t in shift_plan)

        self.assertTrue(sd04b_replay_gate(shift_plan, blind_rows))
        self.assertFalse(sd04b_replay_gate(shift_plan, leaky_yoked_rows))
        self.assertFalse(sd04b_replay_gate(shift_plan, late_forecast_rows))
        self.assertFalse(sd04b_replay_gate(shift_plan, None))

        sched = issue_synthetic_schedule("SD-04B", block_id=303)
        sub = _build_clean_submission(sched)
        self.assertTrue(dry_run_trial_arm_gate(sched, sub))
        self.assertFalse(
            dry_run_trial_arm_gate(
                sched, replace(sub, sd04b_replay_rows=leaky_yoked_rows)
            )
        )

    def test_10_empirical_hypothesis_and_zero_live_trials_firewall(self) -> None:
        self.assertEqual(LIVE_HUMAN_TRIALS_CLAIMED, 0)
        self.assertEqual(LIVE_HARDWARE_TRIALS_CLAIMED, 0)

        sched = issue_synthetic_schedule("M-ORB-PAD", block_id=9)
        live_sub = _build_clean_submission(sched, live_trials_claimed=1)
        self.assertTrue(trial_arm_structural_gate(sched, live_sub))
        self.assertFalse(dry_run_trial_arm_gate(sched, live_sub))

        ledger_text = _LEDGER_PATH.read_text(encoding="utf-8")
        found_statuses: dict[str, str] = {}
        for line in ledger_text.splitlines():
            if not line.startswith("| "):
                continue
            cells = [c.strip() for c in line.strip().strip("|").split(" | ")]
            if len(cells) == 5:
                cid = cells[0].split()[0]
                if cid in EMPIRICAL_HYPOTHESIS_IDS:
                    found_statuses[cid] = cells[2]
        self.assertEqual(set(found_statuses), set(EMPIRICAL_HYPOTHESIS_IDS))
        for cid, st in found_statuses.items():
            self.assertEqual(
                st,
                "EMPIRICAL_HYPOTHESIS",
                f"{cid} must remain EMPIRICAL_HYPOTHESIS, got {st!r}",
            )

    def test_semantic_mutants_rejected(self) -> None:
        sched = issue_synthetic_schedule("M-ORB-PAD", block_id=77)
        anchor = seal_pre_review_account(
            sched, slot_id=0, commit_tick=9, answer=ANSWER_YES
        )
        equal_tick_forgery = reveal_and_confirm_account(
            anchor,
            review_tick=9,
            revealed_answer=ANSWER_YES,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        self.assertTrue(
            equal_tick_forgery.commit_tick <= equal_tick_forgery.review_tick
        )
        self.assertIsNone(
            unseal_scheduled_response(sched, 0, anchor, equal_tick_forgery)
        )

        retro_anchor = seal_pre_review_account(
            sched, slot_id=0, commit_tick=3, answer=ANSWER_NOTICED_LATER
        )
        retro_rec = reveal_and_confirm_account(
            retro_anchor,
            review_tick=9,
            revealed_answer=ANSWER_NOTICED_LATER,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        self.assertIn(retro_rec.answer, VALID_ANSWERS)
        self.assertIsNone(
            unseal_scheduled_response(sched, 0, retro_anchor, retro_rec)
        )

        clean_anchor = seal_pre_review_account(
            sched, slot_id=0, commit_tick=3, answer=ANSWER_YES
        )
        swapped_rec = reveal_and_confirm_account(
            clean_anchor,
            review_tick=9,
            revealed_answer=ANSWER_NO,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        self.assertTrue(seal_gate_flags(7, 42, 7, 42, 3, 9, True, True, True))
        self.assertIsNone(
            unseal_scheduled_response(sched, 0, clean_anchor, swapped_rec)
        )

        dropped_blk = ScheduledTrialBlock(
            4,
            2,
            (-1, 1),
            (SlotOutcomeRecord(0, True, None), SlotOutcomeRecord(2, True, None)),
        )
        self.assertEqual(dropped_blk.recorded_slots, len(dropped_blk.outcomes))
        self.assertFalse(postselection_free_block(dropped_blk))

        shared_sign = ((6, 2), (-6, -2), (6, 2), (-6, -2))
        _, sa, sb, _, _ = pair_residual_moments(shared_sign)
        self.assertTrue(sa == 0 and sb == 0)
        self.assertFalse(paired_zero_cov(shared_sign))

        shift_plan = ((0, 10), (1, 20), (2, 20), (3, 10))
        leaky_rows = tuple((i, s_t, 5, s_t, 4) for i, s_t in shift_plan)
        self.assertTrue(all(f_t < s_t for _, s_t, f_t, _, _ in leaky_rows))
        self.assertFalse(sd04b_replay_gate(shift_plan, leaky_rows))

    def test_12_zero_float_ast_and_swarm_receipt_custody(self) -> None:
        forbidden = ("fl" + "oat", "comp" + "lex")
        src = _HERE.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(_HERE))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                self.assertNotIn(type(node.value).__name__, forbidden)
            if isinstance(node, ast.Name):
                self.assertNotIn(node.id, forbidden)

        for top in tree.body:
            if isinstance(top, ast.ClassDef):
                for item in top.body:
                    if isinstance(item, ast.FunctionDef) and item.name.startswith(
                        "test_"
                    ):
                        for sub in ast.walk(item):
                            self.assertFalse(
                                isinstance(sub, ast.Return),
                                f"Forbidden return inside {item.name}",
                            )
                            if isinstance(sub, ast.Attribute):
                                self.assertNotEqual(sub.attr, "skipTest")

        swarm_info = verify_m5_swarm_receipt_custody()
        self.assertEqual(swarm_info["verified_packets"], 3)
        self.assertGreaterEqual(int(swarm_info["swarm_checked_theorem_total"]), 120)

    def test_13_regression_r1_sd04b_singleton_no_replay_rejected(self) -> None:
        """(R1) SD-04B submission with 1 self-declared slot, 1 residual pair, and no replay trace -> REJECTED."""
        sched = issue_synthetic_schedule("SD-04B", block_id=303)
        clean_sub = _build_clean_submission(sched)
        self.assertTrue(dry_run_trial_arm_gate(sched, clean_sub))

        r1_attack = replace(
            clean_sub,
            sealed_slots=clean_sub.sealed_slots[:1],
            block=ScheduledTrialBlock(
                issued_slots=1,
                recorded_slots=1,
                declared_fallbacks=sched.declared_fallbacks,
                outcomes=(SlotOutcomeRecord(0, True, None),),
            ),
            held_out_cells={0: ((1, 1),)},
            sd04b_replay_rows=None,
        )
        self.assertFalse(trial_arm_structural_gate(sched, r1_attack))
        self.assertFalse(dry_run_trial_arm_gate(sched, r1_attack))

        # Each R1 component alone also fails closed
        self.assertFalse(
            trial_arm_structural_gate(
                sched, replace(clean_sub, sd04b_replay_rows=None)
            )
        )
        self.assertFalse(
            trial_arm_structural_gate(
                sched,
                replace(
                    clean_sub,
                    block=ScheduledTrialBlock(
                        issued_slots=1,
                        recorded_slots=1,
                        declared_fallbacks=sched.declared_fallbacks,
                        outcomes=(SlotOutcomeRecord(0, True, None),),
                    ),
                ),
            )
        )

    def test_14_regression_r2_anchor_metadata_mutation_rejected(self) -> None:
        """(R2) Anchor speaker, event, block, and salt metadata mutated while keeping digest unchanged -> REJECTED."""
        sched = issue_synthetic_schedule("M-ORB-PAD", block_id=101)
        clean_sub = _build_clean_submission(sched)
        base_anchor, base_rec = clean_sub.sealed_slots[0]
        forged_salt_hex = sha256_hex(b"forged-metadata-salt")

        # R2a: Anchor metadata mutated, digest bytes unchanged, record unchanged
        mutated_anchor = replace(
            base_anchor,
            speaker=99,
            event=88,
            block_id=777,
            salt_hex=forged_salt_hex,
        )
        self.assertEqual(mutated_anchor.commitment_hex, base_anchor.commitment_hex)
        self.assertFalse(
            verify_slot_seal_against_schedule(sched, 0, mutated_anchor, base_rec)
        )
        sub_r2a = replace(
            clean_sub,
            sealed_slots=((mutated_anchor, base_rec),) + clean_sub.sealed_slots[1:],
        )
        self.assertFalse(trial_arm_structural_gate(sched, sub_r2a))

        # R2b: Both anchor and record co-mutated (and even checked against a matching forged schedule)
        # while keeping the old commitment_hex bytes unchanged -> full-tuple HMAC recomputation rejects!
        co_mutated_rec = replace(
            base_rec,
            speaker=99,
            event=88,
            block_id=777,
            salt_hex=forged_salt_hex,
        )
        self.assertEqual(co_mutated_rec.commitment_hex, base_anchor.commitment_hex)
        self.assertFalse(
            verify_slot_seal_against_schedule(
                sched, 0, mutated_anchor, co_mutated_rec
            )
        )
        forged_sched = replace(
            sched,
            expected_speaker=99,
            expected_event=88,
            block_id=777,
        )
        self.assertFalse(
            verify_slot_seal_against_schedule(
                forged_sched, 0, mutated_anchor, co_mutated_rec
            )
        )

    def test_15_regression_r3_valid_cannot_tell_retained_in_denominator(self) -> None:
        """(R3) Validly committed cannotTell response -> ACCEPTED and retained in scheduled denominator N."""
        sched = issue_synthetic_schedule("C-RIM-FRESH", block_id=202)
        answers = (ANSWER_YES, ANSWER_CANNOT_TELL, ANSWER_NO, ANSWER_YES)
        sub_with_cannot_tell = _build_clean_submission(sched, answers=answers)

        self.assertTrue(dry_run_trial_arm_gate(sched, sub_with_cannot_tell))
        admitted = unseal_all_scheduled_slots(
            sched, sub_with_cannot_tell.sealed_slots
        )
        self.assertEqual(
            admitted,
            (
                RESP_BINARY_TRUE,
                RESP_UNDECIDED_CANNOT_TELL,
                RESP_BINARY_FALSE,
                RESP_BINARY_TRUE,
            ),
        )
        if admitted is None:
            self.fail("Expected admitted responses")
        self.assertEqual(len(admitted), sched.planned_slots)

        # cannotTell contributes 0 binary hits while keeping denominator N = 4
        targets = (True, True, False, True)
        hits = sum(
            response_binary_hit(r, t)
            for r, t in zip(admitted, targets, strict=True)
        )
        self.assertEqual(Fraction(hits, len(admitted)), Fraction(3, 4))

        # Finding 4 regression: complete 100% cannotTell submission is accepted and summarized separately
        all_ct_rim = _build_clean_submission(
            sched, answers=(ANSWER_CANNOT_TELL,) * sched.planned_slots
        )
        self.assertTrue(trial_arm_structural_gate(sched, all_ct_rim))
        self.assertTrue(dry_run_trial_arm_gate(sched, all_ct_rim))
        ct_admitted = unseal_all_scheduled_slots(sched, all_ct_rim.sealed_slots)
        self.assertEqual(ct_admitted, (RESP_UNDECIDED_CANNOT_TELL,) * 4)
        ct_summary = summarize_submission_realized_outcomes(sched, all_ct_rim)
        self.assertIsNotNone(ct_summary)
        if ct_summary is None:
            self.fail("Expected summary dict for valid cannotTell submission")
        self.assertTrue(ct_summary["all_undecided"])
        self.assertEqual(ct_summary["binary_response_count"], 0)
        self.assertEqual(ct_summary["undecided_cannot_tell_count"], 4)

        # Dropping the cannotTell row fails AB-PHYS-09 / schedule completeness
        dropped_cannot_tell = replace(
            sub_with_cannot_tell,
            sealed_slots=(
                sub_with_cannot_tell.sealed_slots[0],
                sub_with_cannot_tell.sealed_slots[2],
                sub_with_cannot_tell.sealed_slots[3],
            ),
        )
        self.assertFalse(trial_arm_structural_gate(sched, dropped_cannot_tell))

    def test_16_regression_r4_singleton_residual_pair_rejected(self) -> None:
        """(R4) Singleton residual pair (n = 1) -> REJECTED by covariance and combined gates."""
        for a_val in (-3, 0, 1, 5):
            for b_val in (-2, 0, 1, 7):
                self.assertFalse(paired_zero_cov(((a_val, b_val),)))
                with self.assertRaises(ValueError):
                    fraction_covariance(((a_val, b_val),))

        sched = issue_synthetic_schedule("M-ORB-PAD", block_id=101)
        clean_sub = _build_clean_submission(sched)
        singleton_sub = replace(
            clean_sub,
            held_out_cells={0: ((1, 1),), 1: ((1, 2), (1, 5), (3, 2), (3, 5))},
        )
        self.assertFalse(
            scheduled_held_out_cov_gate(sched, singleton_sub.held_out_cells)
        )
        self.assertFalse(trial_arm_structural_gate(sched, singleton_sub))

    def test_17_regression_r5_single_condition_per_report_cell_rejected(self) -> None:
        """(R5) Only 1 observed condition per report cell -> REJECTED by constant-rate / replay-leakage gate."""
        single_cond_trials = tuple(
            (r_a, r_b, 1, 1, 98 if r_a == r_b else 4)
            for r_a in (-1, 1)
            for r_b in (-1, 1)
        )
        self.assertFalse(within_cell_pad_leakage_zero(single_cond_trials))

        sched = issue_synthetic_schedule("M-ORB-PAD", block_id=101)
        clean_sub = _build_clean_submission(sched)
        r5_sub = replace(clean_sub, conditioned_cell_trials=single_cond_trials)
        self.assertFalse(trial_arm_structural_gate(sched, r5_sub))
        self.assertFalse(dry_run_trial_arm_gate(sched, r5_sub))

    def test_18_m_orb_pad_schedule_condition_cloning_rejected(self) -> None:
        """(R6) Replace 8 distinct M-ORB-PAD conditions with 8 copies of condition 0 -> REJECTED."""
        sched = issue_synthetic_schedule("M-ORB-PAD", block_id=101)
        clean_sub = _build_clean_submission(sched)
        self.assertTrue(verify_issued_schedule(sched))
        self.assertTrue(dry_run_trial_arm_gate(sched, clean_sub))

        first_cond = sched.orb_pad_cases[0]
        cloned_cases_8 = (first_cond,) * 8

        # Variant A: Mutate schedule.orb_pad_cases and submission.orb_pad_trials under original digest & seals
        sched_case_list_only = replace(sched, orb_pad_cases=cloned_cases_8)
        sub_cloned_orig_seals = replace(clean_sub, orb_pad_trials=cloned_cases_8)
        self.assertEqual(sched_case_list_only.schedule_digest, sched.schedule_digest)
        self.assertFalse(verify_issued_schedule(sched_case_list_only))
        self.assertFalse(trial_arm_structural_gate(sched, sub_cloned_orig_seals))
        self.assertFalse(
            trial_arm_structural_gate(sched_case_list_only, sub_cloned_orig_seals)
        )
        self.assertFalse(
            dry_run_trial_arm_gate(sched_case_list_only, sub_cloned_orig_seals)
        )

        # Variant B: Clone row 0 across all 8 schedule rows AND orb_pad_cases under original digest & seals
        cloned_rows_8: list[dict[str, object]] = []
        base_row_0 = canonical_schedule_row_payload(sched.rows[0])
        for slot_i in range(8):
            r_copy = dict(base_row_0)
            r_copy["slot"] = slot_i
            cloned_rows_8.append(r_copy)

        sched_rows_cloned_orig_digest = replace(
            sched,
            orb_pad_cases=cloned_cases_8,
            rows=tuple(cloned_rows_8),
        )
        self.assertNotEqual(
            compute_issued_schedule_digest(sched_rows_cloned_orig_digest),
            sched_rows_cloned_orig_digest.schedule_digest,
        )
        self.assertFalse(verify_issued_schedule(sched_rows_cloned_orig_digest))
        self.assertFalse(
            verify_slot_seal_against_schedule(
                sched_rows_cloned_orig_digest,
                0,
                clean_sub.sealed_slots[0][0],
                clean_sub.sealed_slots[0][1],
            )
        )
        self.assertFalse(
            trial_arm_structural_gate(
                sched_rows_cloned_orig_digest, sub_cloned_orig_seals
            )
        )
        self.assertFalse(
            dry_run_trial_arm_gate(
                sched_rows_cloned_orig_digest, sub_cloned_orig_seals
            )
        )

        # Variant C: Even if schedule_digest, row salts, and all 8 slot seals are freshly recomputed on 8 copies
        # of condition 0, the row-derived 8-case counterphase completeness check still REJECTS it!
        sched_rows_cloned_rehashed = rebuild_schedule_with_recomputed_digest(
            sched_rows_cloned_orig_digest
        )
        self.assertEqual(
            sched_rows_cloned_rehashed.schedule_digest,
            compute_issued_schedule_digest(sched_rows_cloned_rehashed),
        )
        self.assertIsNone(
            derive_orb_pad_cases_from_rows(sched_rows_cloned_rehashed.rows)
        )
        sub_cloned_rehashed_seals = replace(
            _build_clean_submission(sched_rows_cloned_rehashed),
            orb_pad_trials=cloned_cases_8,
        )
        self.assertFalse(verify_issued_schedule(sched_rows_cloned_rehashed))
        self.assertFalse(
            trial_arm_structural_gate(
                sched_rows_cloned_rehashed, sub_cloned_rehashed_seals
            )
        )
        self.assertFalse(
            dry_run_trial_arm_gate(
                sched_rows_cloned_rehashed, sub_cloned_rehashed_seals
            )
        )

    def test_20_m10_m13_adversarial_bypasses_rejected(self) -> None:
        """Kill M10 (5 bypass attacks) and M13 (x,y swap) attacks fail-closed."""
        # Attack A: missing slot_salt_sha256 rejected
        sched_orb = issue_synthetic_schedule("M-ORB-PAD", block_id=101)
        rows_no_salt = tuple({k: v for k, v in r.items() if k != "slot_salt_sha256"} for r in sched_orb.rows)
        self.assertFalse(verify_issued_schedule(replace(sched_orb, rows=rows_no_salt)))

        # Attack B: disallowed RimCondition cross-pairings rejected
        sched_rim = issue_synthetic_schedule("C-RIM-FRESH", block_id=202)
        bad_rim_rows = list(dict(r) for r in sched_rim.rows)
        bad_rim_rows[0]["viewing_mode"] = "live_access"
        bad_rim_rows[0]["second_rim_condition"] = "dim_control"
        sched_bad_rim = rebuild_schedule_with_recomputed_digest(
            replace(sched_rim, rows=tuple(bad_rim_rows))
        )
        self.assertFalse(verify_issued_schedule(sched_bad_rim))

        # Attack C: forged negative f_tick / forecast / mismatched forecast_tick rejected
        sched_sd = issue_synthetic_schedule("SD-04B", block_id=303)
        sub_sd = _build_clean_submission(sched_sd)
        forged_sd_rows = tuple((i, s_t, -999, -12345, None) for i, s_t in sched_sd.sd04b_shift_plan)
        self.assertFalse(dry_run_trial_arm_gate(sched_sd, replace(sub_sd, sd04b_replay_rows=forged_sd_rows)))
        mismatch_ftick_rows = tuple((i, s_t, 4, 10, None) for i, s_t in sched_sd.sd04b_shift_plan)
        self.assertFalse(dry_run_trial_arm_gate(sched_sd, replace(sub_sd, sd04b_replay_rows=mismatch_ftick_rows)))

        # Attack D: shrunk planned_report_cells rejected
        sched_shrunk = rebuild_schedule_with_recomputed_digest(
            replace(sched_orb, planned_report_cells=((-1, -1),))
        )
        self.assertFalse(verify_issued_schedule(sched_shrunk))

        # E: Complete 100% cannotTell and complete 100% valid-fallback blocks remain accepted and
        # report realized counts separately, while invalid fallbacks or noticed_later remain rejected.
        sub_orb = _build_clean_submission(sched_orb)
        all_ct = _build_clean_submission(
            sched_orb, answers=tuple(ANSWER_CANNOT_TELL for _ in range(sched_orb.planned_slots))
        )
        self.assertTrue(dry_run_trial_arm_gate(sched_orb, all_ct))
        all_ct_summary = summarize_submission_realized_outcomes(sched_orb, all_ct)
        self.assertIsNotNone(all_ct_summary)
        if all_ct_summary is None:
            self.fail("Expected outcome summary for complete all-cannotTell submission")
        self.assertTrue(all_ct_summary["all_undecided"])
        self.assertEqual(all_ct_summary["undecided_cannot_tell_count"], sched_orb.planned_slots)
        self.assertEqual(all_ct_summary["binary_response_count"], 0)

        bad_noticed = _build_clean_submission(
            sched_orb,
            answers=(ANSWER_NOTICED_LATER,)
            + tuple(ANSWER_CANNOT_TELL for _ in range(sched_orb.planned_slots - 1)),
        )
        self.assertFalse(dry_run_trial_arm_gate(sched_orb, bad_noticed))

        all_missed_blk = ScheduledTrialBlock(
            issued_slots=sched_orb.planned_slots,
            recorded_slots=sched_orb.planned_slots,
            declared_fallbacks=sched_orb.declared_fallbacks,
            outcomes=tuple(
                SlotOutcomeRecord(slot=i, clicked=False, fallback=sched_orb.declared_fallbacks[0])
                for i in range(sched_orb.planned_slots)
            ),
        )
        sub_all_missed = replace(sub_orb, block=all_missed_blk)
        self.assertTrue(dry_run_trial_arm_gate(sched_orb, sub_all_missed))
        all_missed_summary = summarize_submission_realized_outcomes(sched_orb, sub_all_missed)
        self.assertIsNotNone(all_missed_summary)
        if all_missed_summary is None:
            self.fail("Expected outcome summary for complete all-missed valid-fallback block")
        self.assertTrue(all_missed_summary["zero_detections"])
        self.assertEqual(all_missed_summary["clicked_count"], 0)
        self.assertEqual(all_missed_summary["fallback_count"], sched_orb.planned_slots)

        bad_missed_blk = ScheduledTrialBlock(
            issued_slots=sched_orb.planned_slots,
            recorded_slots=sched_orb.planned_slots,
            declared_fallbacks=sched_orb.declared_fallbacks,
            outcomes=tuple(
                SlotOutcomeRecord(slot=i, clicked=False, fallback=None if i == 0 else sched_orb.declared_fallbacks[0])
                for i in range(sched_orb.planned_slots)
            ),
        )
        self.assertFalse(dry_run_trial_arm_gate(sched_orb, replace(sub_orb, block=bad_missed_blk)))

        # M13: x,y retention in derive_orb_pad_xy_cases_from_rows detects swapped (x, y)
        xy_orig = derive_orb_pad_xy_cases_from_rows(sched_orb.rows)
        self.assertIsNotNone(xy_orig)
        swapped_rows = list(dict(r) for r in sched_orb.rows)
        swapped_rows[0]["x"], swapped_rows[1]["x"] = swapped_rows[1]["x"], swapped_rows[0]["x"]
        swapped_rows[0]["y"], swapped_rows[1]["y"] = swapped_rows[1]["y"], swapped_rows[0]["y"]
        xy_swapped = derive_orb_pad_xy_cases_from_rows(swapped_rows)
        self.assertNotEqual(xy_orig, xy_swapped)
        self.assertFalse(verify_issued_schedule(replace(sched_orb, rows=tuple(swapped_rows))))

    def test_19_empty_schedule_rows_rejected_all_three_arms(self) -> None:
        """(R7) Removing every schedule row is rejected across M-ORB-PAD, C-RIM-FRESH, and SD-04B."""
        for arm_name, blk_id in (
            ("M-ORB-PAD", 101),
            ("C-RIM-FRESH", 202),
            ("SD-04B", 303),
        ):
            with self.subTest(arm=arm_name):
                sched = issue_synthetic_schedule(arm_name, block_id=blk_id)
                clean_sub = _build_clean_submission(sched)
                self.assertTrue(dry_run_trial_arm_gate(sched, clean_sub))

                # Variant A: Empty rows=() while keeping planned_slots, case tuples, original digest & seals
                empty_rows_orig_digest = replace(sched, rows=())
                self.assertFalse(verify_issued_schedule(empty_rows_orig_digest))
                self.assertFalse(
                    trial_arm_structural_gate(empty_rows_orig_digest, clean_sub)
                )
                self.assertFalse(
                    dry_run_trial_arm_gate(empty_rows_orig_digest, clean_sub)
                )

                # Variant B: Empty rows=() with recomputed digest while keeping planned_slots > 0
                empty_rows_rehashed_nonzero = rebuild_schedule_with_recomputed_digest(
                    empty_rows_orig_digest
                )
                self.assertEqual(
                    empty_rows_rehashed_nonzero.schedule_digest,
                    compute_issued_schedule_digest(empty_rows_rehashed_nonzero),
                )
                self.assertFalse(verify_issued_schedule(empty_rows_rehashed_nonzero))
                self.assertFalse(
                    trial_arm_structural_gate(
                        empty_rows_rehashed_nonzero, clean_sub
                    )
                )

                # Variant C: Empty rows=(), planned_slots=0, empty case lists, both original and recomputed digest
                empty_zero_orig = replace(
                    sched,
                    planned_slots=0,
                    orb_pad_cases=(),
                    rim_reference_trace=(),
                    sd04b_shift_plan=(),
                    rows=(),
                )
                empty_zero_rehashed = rebuild_schedule_with_recomputed_digest(
                    empty_zero_orig
                )
                empty_sub = TrialArmSubmission(
                    arm=arm_name,
                    declared_protocol=sched.protocol_id,
                    block_id=blk_id,
                    sealed_slots=(),
                    block=ScheduledTrialBlock(
                        issued_slots=0,
                        recorded_slots=0,
                        declared_fallbacks=sched.declared_fallbacks,
                        outcomes=(),
                    ),
                    held_out_cells=clean_sub.held_out_cells,
                    conditioned_cell_trials=clean_sub.conditioned_cell_trials,
                    orb_pad_trials=() if arm_name == "M-ORB-PAD" else None,
                    rim_submitted_den=0,
                    rim_word_rows=() if arm_name == "C-RIM-FRESH" else None,
                    sd04b_replay_rows=() if arm_name == "SD-04B" else None,
                    live_trials_claimed=0,
                )
                for candidate_sched in (empty_zero_orig, empty_zero_rehashed):
                    self.assertFalse(verify_issued_schedule(candidate_sched))
                    self.assertFalse(
                        trial_arm_structural_gate(candidate_sched, empty_sub)
                    )
                    self.assertFalse(
                        dry_run_trial_arm_gate(candidate_sched, empty_sub)
                    )

    def test_receipt_binding_when_present(self) -> None:
        verify_receipt_file(_DEFAULT_RECEIPT_PATH)

    def test_write_receipt_custom_path_with_stale_default(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            tmp_root = Path(tmp_dir)
            stale_path = tmp_root / "stale_default.json"
            stale_path.write_text(
                '{"status": "BROKEN"}\n', encoding="utf-8", newline="\n"
            )
            custom_out = tmp_root / "custom_m5_receipt.json"
            written = write_receipt(custom_out, verbosity=0)
            self.assertEqual(written["status"], "PASS")
            self.assertEqual(written["generation_tests_run"], 20)
            self.assertEqual(written["generation_tests_passed"], 20)
            verify_receipt_file(custom_out)
            self.assertNotIn(b"\r", custom_out.read_bytes())


def _discover_test_partition() -> tuple[list[str], list[str], list[str]]:
    all_names = sorted(
        name
        for name in dir(PreregisteredTabletopHarnessTests)
        if name.startswith("test_")
    )
    gen_names = [n for n in all_names if n not in _RECEIPT_REPLAY_ONLY_TESTS]
    replay_names = [n for n in all_names if n in _RECEIPT_REPLAY_ONLY_TESTS]
    return all_names, gen_names, replay_names


def _has_raw_host_path(cmd: str, repo_root: Path) -> bool:
    if str(repo_root) in cmd or repo_root.as_posix() in cmd:
        return True
    if re.search(r"[A-Za-z]:[\\/]", cmd):
        return True
    return any(tok in cmd for tok in ("/tmp/", "/var/", "/Users/", "/home/"))


def verify_receipt_file(receipt_path: Path) -> None:
    if not receipt_path.is_file():
        raise ValueError(f"Missing M5 harness receipt: {receipt_path}")
    raw_bytes = receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"CR byte detected in {receipt_path}")
    payload = json.loads(raw_bytes.decode("utf-8"))
    if (
        payload.get("AuthorityEffect") != "None"
        or payload.get("schema")
        != "omega_codex.chalmers.preregistered_tabletop_harness.v1"
        or payload.get("status") != "PASS"
        or payload.get("arithmetic_domain") != "exact_int_bool_fraction_sha256_only"
        or payload.get("zero_float_ast_verified") is not True
        or payload.get("live_human_trials_claimed") != 0
        or payload.get("live_hardware_trials_claimed") != 0
    ):
        raise ValueError(f"Receipt {receipt_path} header/status invalid")

    py_ver = payload.get("python_version")
    if not isinstance(py_ver, str) or not re.fullmatch(
        r"\d+\.\d+\.\d+(?:[a-z0-9.+-]*)", py_ver
    ):
        raise ValueError(f"Receipt {receipt_path} python_version invalid")
    checked_at = payload.get("checked_at_utc")
    if not isinstance(checked_at, str) or not re.fullmatch(
        r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:Z|\+00:00)", checked_at
    ):
        raise ValueError(f"Receipt {receipt_path} checked_at_utc invalid")

    for legacy_key in ("tests_run", "tests_passed", "test_names"):
        if legacy_key in payload:
            raise ValueError(
                f"Receipt {receipt_path} contains ambiguous legacy key {legacy_key!r}"
            )

    rel_src = _HERE.relative_to(_REPO_ROOT).as_posix()
    expected_replay_cmd = f"py -3.12 {rel_src} -v"
    expected_gen_prefix = f"py -3.12 {rel_src} --write-receipt "
    if payload.get("command") != expected_replay_cmd:
        raise ValueError(f"Receipt {receipt_path} command mismatch")
    gen_cmd = payload.get("generation_command")
    if (
        not isinstance(gen_cmd, str)
        or not gen_cmd.startswith(expected_gen_prefix)
        or not gen_cmd[len(expected_gen_prefix) :].strip()
        or _has_raw_host_path(gen_cmd, _REPO_ROOT)
    ):
        raise ValueError(f"Receipt {receipt_path} generation_command invalid")

    if payload.get("source_path") != rel_src:
        raise ValueError(f"Receipt {receipt_path} source_path mismatch")
    if payload.get("source_sha256") != sha256_hex(_HERE.read_bytes()):
        raise ValueError(f"Receipt {receipt_path} source_sha256 mismatch")

    all_names, gen_names, replay_names = _discover_test_partition()
    gen_run = payload.get("generation_tests_run")
    gen_passed = payload.get("generation_tests_passed")
    if (
        type(gen_run) is not int
        or type(gen_passed) is not int
        or gen_run != len(gen_names)
        or gen_passed != len(gen_names)
        or payload.get("generation_test_names") != gen_names
    ):
        raise ValueError(f"Receipt {receipt_path} generation test metadata mismatch")

    post_chk = payload.get("post_write_binding_check")
    if (
        not isinstance(post_chk, dict)
        or post_chk.get("function") != "verify_receipt_file"
        or post_chk.get("verified_target_after_write") is not True
    ):
        raise ValueError(f"Receipt {receipt_path} post_write_binding_check invalid")

    replay_info = payload.get("full_suite_replay")
    if (
        not isinstance(replay_info, dict)
        or replay_info.get("command") != expected_replay_cmd
        or replay_info.get("executed_during_generation") is not False
        or type(replay_info.get("total_test_count")) is not int
        or replay_info.get("total_test_count") != len(all_names)
        or type(replay_info.get("replay_only_test_count")) is not int
        or replay_info.get("replay_only_test_count") != len(replay_names)
        or replay_info.get("replay_only_test_names") != replay_names
        or replay_info.get("all_test_names") != all_names
    ):
        raise ValueError(f"Receipt {receipt_path} full_suite_replay mismatch")

    expected_summary = json.loads(json.dumps(build_harness_summary()))
    if payload.get("audit_summary") != expected_summary:
        raise ValueError(f"Receipt {receipt_path} audit_summary mismatch")


def write_receipt(out_path: Path, *, verbosity: int = 0) -> dict[str, object]:
    rel_src = _HERE.relative_to(_REPO_ROOT).as_posix()
    all_names, gen_names, replay_names = _discover_test_partition()

    suite = unittest.TestSuite(
        PreregisteredTabletopHarnessTests(name) for name in gen_names
    )
    runner_buf = io.StringIO()
    result = unittest.TextTestRunner(stream=runner_buf, verbosity=verbosity).run(
        suite
    )
    if verbosity >= 2:
        sys.stderr.write(runner_buf.getvalue())
    if not result.wasSuccessful() or result.testsRun != len(gen_names):
        raise RuntimeError(
            f"Generation test suite failed; refusing to emit receipt:\n{runner_buf.getvalue()}"
        )
    if len(result.skipped) != 0:
        raise RuntimeError("Unexpected skipped tests during receipt generation")

    gen_passed = result.testsRun - len(result.failures) - len(result.errors)
    try:
        rel_out = out_path.resolve().relative_to(_REPO_ROOT).as_posix()
    except ValueError:
        rel_out = "<custom_path>"

    receipt: dict[str, object] = {
        "AuthorityEffect": "None",
        "schema": "omega_codex.chalmers.preregistered_tabletop_harness.v1",
        "status": "PASS",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "generation_command": f"py -3.12 {rel_src} --write-receipt {rel_out}",
        "command": f"py -3.12 {rel_src} -v",
        "python_version": platform.python_version(),
        "arithmetic_domain": "exact_int_bool_fraction_sha256_only",
        "zero_float_ast_verified": True,
        "live_human_trials_claimed": LIVE_HUMAN_TRIALS_CLAIMED,
        "live_hardware_trials_claimed": LIVE_HARDWARE_TRIALS_CLAIMED,
        "source_path": rel_src,
        "source_sha256": sha256_hex(_HERE.read_bytes()),
        "generation_tests_run": result.testsRun,
        "generation_tests_passed": gen_passed,
        "generation_test_names": gen_names,
        "post_write_binding_check": {
            "function": "verify_receipt_file",
            "verified_target_after_write": True,
        },
        "full_suite_replay": {
            "command": f"py -3.12 {rel_src} -v",
            "executed_during_generation": False,
            "total_test_count": len(all_names),
            "replay_only_test_count": len(replay_names),
            "replay_only_test_names": replay_names,
            "all_test_names": all_names,
        },
        "audit_summary": build_harness_summary(),
    }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        newline="\n",
        dir=out_path.parent,
        prefix=f".{out_path.name}.",
        suffix=".tmp",
        delete=False,
    ) as tmp_f:
        tmp_f.write(json.dumps(receipt, indent=2) + "\n")
        tmp_path = Path(tmp_f.name)
    try:
        verify_receipt_file(tmp_path)
        tmp_path.replace(out_path)
        verify_receipt_file(out_path)
    finally:
        tmp_path.unlink(missing_ok=True)
    return receipt


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if any(
        arg == "--write-receipt" or arg.startswith("--write-receipt=")
        for arg in args
    ):
        parser = argparse.ArgumentParser(
            prog="preregistered_tabletop_harness.py",
            description="Generate and bind-verify M5 preregistered tabletop harness receipt.",
        )
        parser.add_argument(
            "--write-receipt",
            nargs="?",
            const=str(_DEFAULT_RECEIPT_PATH),
            default=None,
            help="Destination path for the generated JSON receipt.",
        )
        parser.add_argument(
            "-v",
            "--verbose",
            action="store_true",
            help="Enable verbose test runner output during receipt generation.",
        )
        parser.add_argument(
            "-q",
            "--quiet",
            action="store_true",
            help="Suppress receipt generation status line.",
        )
        parsed = parser.parse_args(args)
        dest_raw = str(parsed.write_receipt or "").strip()
        if not dest_raw or dest_raw.startswith("-"):
            parser.error("--write-receipt requires a valid destination path")
        receipt_dest = Path(dest_raw)
        receipt = write_receipt(
            receipt_dest, verbosity=2 if parsed.verbose else 0
        )
        replay_meta = receipt["full_suite_replay"]
        if not isinstance(replay_meta, dict):
            raise RuntimeError("Invalid full_suite_replay in receipt")
        if not parsed.quiet:
            print(
                f"Wrote receipt {receipt_dest} (status={receipt['status']}, "
                f"sha256={str(receipt['source_sha256'])[:16]}..., "
                f"generation_tests={receipt['generation_tests_passed']}/{receipt['generation_tests_run']}, "
                f"post_write_binding=PASS, "
                f"full_replay_tests={replay_meta['total_test_count']})"
            )
        return 0

    prog = unittest.main(module=__name__, argv=[sys.argv[0], *args], exit=False)
    return 0 if prog.result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
