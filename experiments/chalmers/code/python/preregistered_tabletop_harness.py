"""Preregistered tabletop custody, DER-16571 seal, AB-PHYS-09, and AB-PHYS-13 harness.

AuthorityEffect: None.
Arithmetic domain: exact int, bool, and fractions.Fraction only (zero non-exact numbers).
Live empirical trials claimed: 0 live human trials, 0 live hardware trials.

Consolidates verified off-context swarm witnesses from:
  - 01_proposer_fugu_ultra (fugu:fugu-ultra, resp-b6462ec82ffc)
  - 02_opponent_openai_frontier (openai:gpt-6.2-sol, resp_0b47cc5a10e546aa016b0380b7653c87d2a75421752842336f)
  - 03_hygiene_gpt54_mini (openai:gpt-5.4-mini, resp_0d704a0364283987016b037f7141b487d287b9e62e47d2f69e)

Usage from repository root:
    py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py --write-receipt
    py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py -v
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


def derive_slot_salt(arm: str, block_id: int, speaker: int, event: int) -> bytes:
    return sha256_bytes(
        frame_fields(
            "m5-slot-salt",
            arm,
            _require_exact_int(block_id, "block_id"),
            _require_exact_int(speaker, "speaker"),
            _require_exact_int(event, "event"),
        )
    )


def compute_commitment_digest(
    *,
    key: bytes,
    speaker: int,
    event: int,
    commit_tick: int,
    answer: str,
    salt: bytes,
) -> bytes:
    if answer not in VALID_ANSWERS:
        raise ValueError(f"Unknown DER-16571 answer token: {answer!r}")
    payload = frame_fields(
        "m5-commit-v1",
        _require_exact_int(speaker, "speaker"),
        _require_exact_int(event, "event"),
        _require_exact_int(commit_tick, "commit_tick"),
        answer,
        salt,
    )
    return hmac_sha256_manual(key, payload)


@dataclass(frozen=True)
class PreReviewSealAnchor:
    speaker: int
    event: int
    block_id: int
    commit_tick: int
    salt_hex: str
    commitment_hex: str


@dataclass(frozen=True)
class RevealedAccountRecord:
    speaker: int
    event: int
    block_id: int
    commit_tick: int
    review_tick: int
    sealed_before_review: bool
    confirmed_at_readback: bool
    answer: str
    salt_hex: str
    commitment_hex: str


def seal_pre_review_account(
    *,
    arm: str,
    block_id: int,
    speaker: int,
    event: int,
    commit_tick: int,
    answer: str,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> PreReviewSealAnchor:
    salt = derive_slot_salt(arm, block_id, speaker, event)
    digest = compute_commitment_digest(
        key=key,
        speaker=speaker,
        event=event,
        commit_tick=commit_tick,
        answer=answer,
        salt=salt,
    )
    return PreReviewSealAnchor(
        speaker=_require_exact_int(speaker, "speaker"),
        event=_require_exact_int(event, "event"),
        block_id=_require_exact_int(block_id, "block_id"),
        commit_tick=_require_exact_int(commit_tick, "commit_tick"),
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
        speaker=anchor.speaker,
        event=anchor.event,
        block_id=anchor.block_id,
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


def commit_matches_reveal(
    arm: str,
    record: RevealedAccountRecord,
    *,
    anchor: PreReviewSealAnchor | None = None,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> bool:
    if record.answer not in VALID_ANSWERS:
        return False
    try:
        salt_bytes = bytes.fromhex(record.salt_hex)
        commit_bytes = bytes.fromhex(record.commitment_hex)
    except ValueError:
        return False
    expected_salt = derive_slot_salt(
        arm, record.block_id, record.speaker, record.event
    )
    if not hmac.compare_digest(salt_bytes, expected_salt):
        return False
    recomputed = compute_commitment_digest(
        key=key,
        speaker=record.speaker,
        event=record.event,
        commit_tick=record.commit_tick,
        answer=record.answer,
        salt=salt_bytes,
    )
    if not hmac.compare_digest(recomputed, commit_bytes):
        return False
    if anchor is not None:
        if record.commit_tick != anchor.commit_tick:
            return False
        if not hmac.compare_digest(
            commit_bytes, bytes.fromhex(anchor.commitment_hex)
        ):
            return False
    return True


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


def unseal_attribution(
    arm: str,
    expected_speaker: int,
    expected_event: int,
    record: RevealedAccountRecord,
    *,
    anchor: PreReviewSealAnchor | None = None,
    key: bytes = SYNTHETIC_DRY_RUN_KEY,
) -> bool | None:
    cm = commit_matches_reveal(arm, record, anchor=anchor, key=key)
    if seal_gate_flags(
        expected_speaker,
        expected_event,
        record.speaker,
        record.event,
        record.commit_tick,
        record.review_tick,
        record.sealed_before_review,
        record.confirmed_at_readback,
        cm,
    ):
        return answer_to_option_bool(record.answer)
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
# AB-PHYS-13: Cleared-Denominator Exact Integer Paired-Error Covariance Gate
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
    return _require_exact_int(n, "n") > 0 and exact_zero_cov_bare(
        n, sum_a, sum_b, sum_ab
    )


def paired_zero_cov(
    pairs: list[tuple[int, int]] | tuple[tuple[int, int], ...]
) -> bool:
    n, sum_a, sum_b, sum_ab, _ = pair_residual_moments(pairs)
    return zero_cov_gate(n, sum_a, sum_b, sum_ab)


def fraction_covariance(
    pairs: list[tuple[int, int]] | tuple[tuple[int, int], ...]
) -> Fraction:
    n, sum_a, sum_b, sum_ab, _ = pair_residual_moments(pairs)
    if n <= 0:
        raise ValueError("Cannot compute covariance on empty paired cell")
    return Fraction(sum_ab, n) - Fraction(sum_a, n) * Fraction(sum_b, n)


# ---------------------------------------------------------------------------
# Deterministic Trial-Block Generator & Combined Dry-Run Trial-Arm Gate
# ---------------------------------------------------------------------------


def _deterministic_sign(seed_label: str, index: int, stream: str) -> int:
    digest = sha256_bytes(frame_fields("m5-sign-stream", seed_label, stream, index))
    return 1 if (digest[0] & 1) == 1 else -1


def generate_trial_block(
    arm: str, block_id: int, multiples: int = 1
) -> dict[str, object]:
    """Deterministically generate preregistered synthetic dry-run trial schedules (0 live trials)."""
    if arm not in ARM_PROTOCOL_BINDINGS:
        raise ValueError(f"Unsupported trial arm: {arm!r}")
    _require_exact_int(block_id, "block_id")
    _require_exact_int(multiples, "multiples")
    if multiples <= 0:
        raise ValueError("multiples must be positive")

    seed_tag = f"{arm}:block:{block_id}"
    eight_hbd = tuple(
        (h, b, d)
        for h in (-1, 1)
        for b in (-1, 1)
        for d in (-1, 1)
    )

    rows: list[dict[str, object]] = []
    if arm == "M-ORB-PAD":
        slot_idx = 0
        for rep in range(multiples):
            for h_val, b_val, d_val in eight_hbd:
                x_bit = (slot_idx // 2) % 2
                y_bit = slot_idx % 2
                ell_a = _deterministic_sign(seed_tag, slot_idx, "ell_a")
                ell_b = _deterministic_sign(seed_tag, slot_idx, "ell_b")
                xi_a = _deterministic_sign(seed_tag, slot_idx, "xi_a")
                xi_b = _deterministic_sign(seed_tag, slot_idx, "xi_b")
                salt = derive_slot_salt(arm, block_id, 1, slot_idx)
                rows.append(
                    {
                        "slot": slot_idx,
                        "replicate": rep,
                        "x": x_bit,
                        "y": y_bit,
                        "h": h_val,
                        "b": b_val,
                        "d": d_val,
                        "ell_a": ell_a,
                        "ell_b": ell_b,
                        "fair_fallback_xi_a": xi_a,
                        "fair_fallback_xi_b": xi_b,
                        "slot_salt_sha256": salt.hex(),
                    }
                )
                slot_idx += 1
    elif arm == "C-RIM-FRESH":
        base_designs = (
            ("live_access", (0, 0), "bright_rim"),
            ("live_access", (0, 1), "bright_rim"),
            ("occluded_caption", (0, 0), "bright_rim"),
            ("occluded_caption", (0, 1), "dim_control"),
        )
        slot_idx = 0
        for rep in range(multiples):
            for mode, occ_pair, second_rim in base_designs:
                salt = derive_slot_salt(arm, block_id, 1, slot_idx)
                rows.append(
                    {
                        "slot": slot_idx,
                        "replicate": rep,
                        "viewing_mode": mode,
                        "occurrence_schedule": list(occ_pair),
                        "second_rim_condition": second_rim,
                        "slot_salt_sha256": salt.hex(),
                    }
                )
                slot_idx += 1
    else:  # SD-04B
        shift_ticks = (10, 20, 20, 10)
        slot_idx = 0
        for rep in range(multiples):
            for s_tick in shift_ticks:
                h_val, b_val, d_val = eight_hbd[slot_idx % len(eight_hbd)]
                salt = derive_slot_salt(arm, block_id, 1, slot_idx)
                rows.append(
                    {
                        "slot": slot_idx,
                        "replicate": rep,
                        "h": h_val,
                        "b": b_val,
                        "d": d_val,
                        "forecast_tick": 5,
                        "unannounced_shift_tick": s_tick,
                        "post_shift_coupling_sign": -1,
                        "slot_salt_sha256": salt.hex(),
                    }
                )
                slot_idx += 1

    manifest_bytes = frame_fields(
        "m5-block-manifest",
        arm,
        ARM_PROTOCOL_BINDINGS[arm],
        block_id,
        len(rows),
        json.dumps(rows, sort_keys=True),
    )
    return {
        "arm": arm,
        "protocol_id": ARM_PROTOCOL_BINDINGS[arm],
        "block_id": block_id,
        "issued_slots": len(rows),
        "live_human_trials_claimed": LIVE_HUMAN_TRIALS_CLAIMED,
        "live_hardware_trials_claimed": LIVE_HARDWARE_TRIALS_CLAIMED,
        "block_commitment_sha256": sha256_hex(manifest_bytes),
        "rows": rows,
    }


@dataclass(frozen=True)
class TrialArmSubmission:
    arm: str
    declared_protocol: str
    speaker: int
    event: int
    anchor: PreReviewSealAnchor
    account: RevealedAccountRecord
    block: ScheduledTrialBlock
    residuals: tuple[tuple[int, int], ...]
    live_trials_claimed: int


def trial_arm_structural_gate(sub: TrialArmSubmission) -> bool:
    expected_proto = ARM_PROTOCOL_BINDINGS.get(sub.arm)
    if expected_proto is None or expected_proto != sub.declared_protocol:
        return False
    attrib = unseal_attribution(
        sub.arm,
        sub.speaker,
        sub.event,
        sub.account,
        anchor=sub.anchor,
    )
    if attrib is None:
        return False
    if not postselection_free_block(sub.block):
        return False
    return paired_zero_cov(sub.residuals)


def dry_run_trial_arm_gate(sub: TrialArmSubmission) -> bool:
    return (
        trial_arm_structural_gate(sub)
        and _require_exact_int(sub.live_trials_claimed, "live_trials_claimed") == 0
    )


def pad_five_frame_movie(h: int, b: int, d: int) -> tuple[int, int, int, int, int]:
    """Spring-centered pad c(u) = 3*h + b*u along excursion u = (0, d, 0, -d, 0)."""
    excursion = (0, d, 0, -d, 0)
    return tuple(3 * h + b * u for u in excursion)


def joint_pre_push_predictor(d: int, frames: tuple[int, int, int, int, int]) -> int:
    delta = frames[1] - frames[0]
    sgn_delta = 1 if delta > 0 else -1
    return d * sgn_delta


def within_cell_pad_leakage_zero(
    trials: tuple[tuple[int, int, int, int, int], ...]
) -> bool:
    """Check zero ballot dependence on true pad signs (z_A, z_B) inside each (r_A, r_B) cell.

    Each tuple is (r_A, r_B, z_A, z_B, ballot_same_num_over_100).
    """
    by_report_cell: dict[tuple[int, int], set[int]] = {}
    for r_a, r_b, _z_a, _z_b, ballot_num in trials:
        cell = (_require_exact_int(r_a), _require_exact_int(r_b))
        by_report_cell.setdefault(cell, set()).add(_require_exact_int(ballot_num))
    return bool(by_report_cell) and all(
        len(rates) == 1 for rates in by_report_cell.values()
    )


def sd04b_replay_gate(
    shift_plan: tuple[tuple[int, int], ...],
    rows: tuple[tuple[int, int, int, int, int | None], ...],
) -> bool:
    """Reject early-cue leakage and post-shift forecast timestamps on SD-04B yoked replay."""
    if tuple((slot_id, s_tick) for slot_id, s_tick, _, _, _ in rows) != shift_plan:
        return False
    early_cues = sum(
        1
        for _, s_tick, _, _, cue_tick in rows
        if cue_tick is not None and cue_tick < s_tick
    )
    if early_cues != 0:
        return False
    return all(f_tick < s_tick for _, s_tick, f_tick, _, _ in rows)


def c_rim_word_gate(
    reference_trace: tuple[tuple[int, int], ...],
    submitted_den: int,
    submitted_rows: tuple[tuple[int, int], ...],
) -> bool:
    return (
        _require_exact_int(submitted_den, "submitted_den") == len(reference_trace)
        and submitted_rows == reference_trace
    )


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


def verify_m5_swarm_receipt_custody(
    swarm_receipt_path: Path = _SWARM_RECEIPT_PATH,
    manifest_path: Path = _MANIFEST_PATH,
    repo_root: Path = _REPO_ROOT,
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
    local_run_files_verified = 0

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
                    local_run_files_verified += 1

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

    balanced_pairs = ((1, 1), (1, -1), (-1, 1), (-1, -1))
    shared_sign_attack = tuple((z * 6, z * 2) for z in (-1, 1, -1, 1))
    _, sa_att, sb_att, sab_att, ccov_att = pair_residual_moments(shared_sign_attack)

    eta = Fraction(9, 10)
    w_factor = Fraction(13254, 15625)
    plus_one_flat_offset = 2 * (ONE - eta) * (ONE - eta) * w_factor

    swarm_meta = verify_m5_swarm_receipt_custody()

    return {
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
        "ab_phys_09_schedule_scores": {
            "postselected_retained_rate": "1",
            "full_schedule_bit0_rate": "3/4",
            "full_schedule_fair_tape_rate": "3/4",
            "gr_post_chsh_postselected_vs_all": ["4", "3/2"],
        },
        "ab_phys_13_covariance_checks": {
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
        self.assertNotEqual(
            derive_slot_salt("M-ORB-PAD", 1, 7, 0),
            derive_slot_salt("M-ORB-PAD", 2, 7, 0),
        )
        self.assertNotEqual(
            derive_slot_salt("M-ORB-PAD", 1, 7, 0),
            derive_slot_salt("C-RIM-FRESH", 1, 7, 0),
        )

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
                                        got = (
                                            answer_to_option_bool(ans)
                                            if ok
                                            else None
                                        )
                                        admissible = (
                                            speaker == 7
                                            and event == 42
                                            and commit_tick < review_tick
                                            and sb
                                            and cr
                                            and cm
                                            and ans in (ANSWER_YES, ANSWER_NO)
                                        )
                                        expected = (
                                            (ans == ANSWER_YES)
                                            if admissible
                                            else None
                                        )
                                        self.assertIs(got, expected)
                                        total += 1
        self.assertEqual(total, 2048)

        # DER-16571 4-trial predetermined proxy disagreement check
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
        anchor = seal_pre_review_account(
            arm="M-ORB-PAD",
            block_id=5,
            speaker=7,
            event=42,
            commit_tick=10,
            answer=ANSWER_YES,
        )
        clean = reveal_and_confirm_account(
            anchor,
            review_tick=20,
            revealed_answer=ANSWER_YES,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        self.assertIs(
            unseal_attribution("M-ORB-PAD", 7, 42, clean, anchor=anchor), True
        )

        anchor_no = seal_pre_review_account(
            arm="C-RIM-FRESH",
            block_id=6,
            speaker=7,
            event=42,
            commit_tick=10,
            answer=ANSWER_NO,
        )
        clean_no = reveal_and_confirm_account(
            anchor_no,
            review_tick=20,
            revealed_answer=ANSWER_NO,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        self.assertIs(
            unseal_attribution(
                "C-RIM-FRESH", 7, 42, clean_no, anchor=anchor_no
            ),
            False,
        )

        rehashed_no = seal_pre_review_account(
            arm="M-ORB-PAD",
            block_id=5,
            speaker=7,
            event=42,
            commit_tick=10,
            answer=ANSWER_NO,
        )
        retro_anchor = seal_pre_review_account(
            arm="M-ORB-PAD",
            block_id=5,
            speaker=7,
            event=42,
            commit_tick=10,
            answer=ANSWER_NOTICED_LATER,
        )

        # All 9 Opponent forgery vectors + cannotTell / speaker / event mismatches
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
                    unseal_attribution(
                        "M-ORB-PAD", 7, 42, forgery, anchor=use_anchor
                    )
                )
        self.assertIsNone(
            unseal_attribution("M-ORB-PAD", 8, 42, clean, anchor=anchor)
        )
        self.assertIsNone(
            unseal_attribution("M-ORB-PAD", 7, 43, clean, anchor=anchor)
        )
        with self.assertRaises(TypeError):
            seal_gate_flags(7, 42, 7, 42, True, 20, True, True, True)

    def test_05_ab_phys_09_missed_click_postselection_detector(self) -> None:
        good_outcomes = (
            SlotOutcomeRecord(0, True, None),
            SlotOutcomeRecord(1, False, -1),
            SlotOutcomeRecord(2, True, None),
            SlotOutcomeRecord(3, False, 1),
        )
        good_block = ScheduledTrialBlock(4, 4, (-1, 1), good_outcomes)
        self.assertTrue(postselection_free_block(good_block))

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

        # Opponent 8-slot CHSH schedule: retained 4/4 vs full-schedule 6/8 under bit-0 and fair tape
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

        # GR-POST double-click postselection control: S_post = 4 at 1/4 coincidence vs S_all = 3/2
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

        # Empty-cell guard against bare N * sumAB == sumA * sumB vacuity at N = 0
        self.assertTrue(exact_zero_cov_bare(0, 0, 3, 5))
        self.assertFalse(zero_cov_gate(0, 0, 3, 5))

        # Shared hidden fair sign Z in {-1, +1} countermodel (AB-PHYS-13):
        # r_A = Z * 6, r_B = Z * 2 => sum_A = 0, sum_B = 0, yet cleared_cov = 192 != 0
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
        # Joint movement + frame predictor achieves 8/8 = 1
        joint_hits = sum(
            1
            for h, b, d in eight_cases
            if joint_pre_push_predictor(d, pad_five_frame_movie(h, b, d)) == b
        )
        self.assertEqual(Fraction(joint_hits, len(eight_cases)), ONE)

        # Every movement-only predictor f(d) -> {-1, +1} caps at 4/8 = 1/2
        for f_neg in (-1, 1):
            for f_pos in (-1, 1):
                hits = sum(
                    1
                    for _h, b, d in eight_cases
                    if (f_pos if d == 1 else f_neg) == b
                )
                self.assertEqual(Fraction(hits, 8), HALF)

        # Every frames-only predictor g(frames) -> {-1, +1} caps at 4/8 = 1/2
        distinct_movies = sorted({pad_five_frame_movie(h, b, d) for h, b, d in eight_cases})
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

        # Raw ballot P(D = SAME | x, y, delta) = 51/100 before switch unsealing (d0 = 1/50, e0 = 0)
        d0 = Fraction(1, 50)
        raw_same_prob = (ONE + d0) * HALF
        self.assertEqual(raw_same_prob, Fraction(51, 100))

        # Fair fallback vs +1 fallback offset on flat clock F (E_ideal = 0) at eta = 9/10
        eta = Fraction(9, 10)
        w_val = Fraction(13254, 15625)
        fair_flat_cd = eta * eta * ZERO
        plus1_flat_cd = 2 * (ONE - eta) * (ONE - eta) * w_val
        self.assertEqual(fair_flat_cd, ZERO)
        self.assertEqual(plus1_flat_cd, Fraction(6627, 390625))

        # Within-(r_A, r_B)-cell zero pad-type leakage vs leaky mutant
        clean_cells = tuple(
            (r_a, r_b, z_a, z_b, 98 if r_a == r_b else 4)
            for r_a in (-1, 1)
            for r_b in (-1, 1)
            for z_a in (-1, 1)
            for z_b in (-1, 1)
        )
        leaky_cells = tuple(
            (r_a, r_b, z_a, z_b, (98 if r_a == r_b else 4) + z_a)
            for r_a in (-1, 1)
            for r_b in (-1, 1)
            for z_a in (-1, 1)
            for z_b in (-1, 1)
        )
        self.assertTrue(within_cell_pad_leakage_zero(clean_cells))
        self.assertFalse(within_cell_pad_leakage_zero(leaky_cells))

        anchor = seal_pre_review_account(
            arm="M-ORB-PAD",
            block_id=101,
            speaker=1,
            event=0,
            commit_tick=3,
            answer=ANSWER_YES,
        )
        acct = reveal_and_confirm_account(
            anchor,
            review_tick=9,
            revealed_answer=ANSWER_YES,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        blk = ScheduledTrialBlock(
            4,
            4,
            (-1, 1),
            (
                SlotOutcomeRecord(0, True, None),
                SlotOutcomeRecord(1, False, -1),
                SlotOutcomeRecord(2, True, None),
                SlotOutcomeRecord(3, False, 1),
            ),
        )
        sub = TrialArmSubmission(
            arm="M-ORB-PAD",
            declared_protocol="QP-03",
            speaker=1,
            event=0,
            anchor=anchor,
            account=acct,
            block=blk,
            residuals=((1, 1), (1, -1), (-1, 1), (-1, -1)),
            live_trials_claimed=0,
        )
        self.assertTrue(dry_run_trial_arm_gate(sub))

    def test_08_c_rim_fresh_ch01_synthetic_dry_run_and_word_gate(self) -> None:
        # Lexical word revision ("glowed" -> "haloed" on live_access vs "glowed" on occluded_caption)
        self.assertEqual(lexical_word_revision("live_access", "glowed"), "haloed")
        self.assertEqual(lexical_word_revision("occluded_caption", "glowed"), "glowed")

        # Initial-word postselection rejection (Opponent CH-01 counterexample)
        ref_trace = ((0, 2), (1, 9), (2, 2), (3, 7))
        filtered = tuple(r for r in ref_trace if r[1] == 2)
        substituted = tuple((i, 2) for i, _ in ref_trace)
        self.assertTrue(c_rim_word_gate(ref_trace, 4, ref_trace))
        self.assertFalse(c_rim_word_gate(ref_trace, 2, filtered))
        self.assertFalse(c_rim_word_gate(ref_trace, 4, filtered))
        self.assertFalse(c_rim_word_gate(ref_trace, 4, substituted))
        self.assertLess(
            Fraction(sum(1 for _, w in ref_trace if w == 2), len(ref_trace)),
            Fraction(sum(1 for _, w in filtered if w == 2), len(filtered)),
        )

        anchor = seal_pre_review_account(
            arm="C-RIM-FRESH",
            block_id=202,
            speaker=2,
            event=1,
            commit_tick=2,
            answer=ANSWER_NO,
        )
        acct = reveal_and_confirm_account(
            anchor,
            review_tick=6,
            revealed_answer=ANSWER_NO,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        blk = ScheduledTrialBlock(
            4,
            4,
            (0,),
            tuple(SlotOutcomeRecord(i, True, None) for i in range(4)),
        )
        sub = TrialArmSubmission(
            arm="C-RIM-FRESH",
            declared_protocol="CH-01",
            speaker=2,
            event=1,
            anchor=anchor,
            account=acct,
            block=blk,
            residuals=((1, 2), (1, 5), (3, 2), (3, 5)),
            live_trials_claimed=0,
        )
        self.assertTrue(dry_run_trial_arm_gate(sub))

    def test_09_sd04b_unannounced_coupling_shift_dry_run_and_leakage_gate(self) -> None:
        # Active 2-probe recalibration scores 1 under correlated sign shift vs 1/2 blinded passive
        sign_shifts = (-1, 1)
        active_hits = 0
        passive_hits = 0
        for shift_sign in sign_shifts:
            for b_orig in (-1, 1):
                b_after = shift_sign * b_orig
                # Active probe executes fresh post-shift probe and observes b_after directly
                active_pred = b_after
                # Blinded yoked passive replay only sees pre-shift transcript (predicting b_orig)
                passive_pred = b_orig
                if active_pred == b_after:
                    active_hits += 1
                if passive_pred == b_after:
                    passive_hits += 1
        self.assertEqual(Fraction(active_hits, 4), ONE)
        self.assertEqual(Fraction(passive_hits, 4), HALF)

        # Opponent SD-04B early-cue yoked replay leakage check
        shift_plan = ((0, 10), (1, 20), (2, 20), (3, 10))
        blind_rows = tuple((i, s_t, 5, 10, None) for i, s_t in shift_plan)
        leaky_yoked_rows = tuple((i, s_t, 5, s_t, 4) for i, s_t in shift_plan)
        late_forecast_rows = tuple((i, s_t, s_t, s_t, None) for i, s_t in shift_plan)

        self.assertTrue(sd04b_replay_gate(shift_plan, blind_rows))
        self.assertFalse(sd04b_replay_gate(shift_plan, leaky_yoked_rows))
        self.assertFalse(sd04b_replay_gate(shift_plan, late_forecast_rows))

        anchor = seal_pre_review_account(
            arm="SD-04B",
            block_id=303,
            speaker=3,
            event=2,
            commit_tick=1,
            answer=ANSWER_YES,
        )
        acct = reveal_and_confirm_account(
            anchor,
            review_tick=4,
            revealed_answer=ANSWER_YES,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        blk = ScheduledTrialBlock(
            4,
            4,
            (-1, 1),
            tuple(SlotOutcomeRecord(i, True, None) for i in range(4)),
        )
        sub = TrialArmSubmission(
            arm="SD-04B",
            declared_protocol="SD-04B",
            speaker=3,
            event=2,
            anchor=anchor,
            account=acct,
            block=blk,
            residuals=((1, 1), (1, -1), (-1, 1), (-1, -1)),
            live_trials_claimed=0,
        )
        self.assertTrue(dry_run_trial_arm_gate(sub))

    def test_10_empirical_hypothesis_and_zero_live_trials_firewall(self) -> None:
        self.assertEqual(LIVE_HUMAN_TRIALS_CLAIMED, 0)
        self.assertEqual(LIVE_HARDWARE_TRIALS_CLAIMED, 0)

        anchor = seal_pre_review_account(
            arm="M-ORB-PAD",
            block_id=9,
            speaker=7,
            event=42,
            commit_tick=3,
            answer=ANSWER_YES,
        )
        acct = reveal_and_confirm_account(
            anchor,
            review_tick=9,
            revealed_answer=ANSWER_YES,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        blk = ScheduledTrialBlock(
            2,
            2,
            (-1, 1),
            (SlotOutcomeRecord(0, True, None), SlotOutcomeRecord(1, True, None)),
        )
        live_sub = TrialArmSubmission(
            arm="M-ORB-PAD",
            declared_protocol="QP-03",
            speaker=7,
            event=42,
            anchor=anchor,
            account=acct,
            block=blk,
            residuals=((1, 1), (1, -1), (-1, 1), (-1, -1)),
            live_trials_claimed=1,
        )
        self.assertTrue(trial_arm_structural_gate(live_sub))
        self.assertFalse(dry_run_trial_arm_gate(live_sub))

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
        anchor = seal_pre_review_account(
            arm="M-ORB-PAD",
            block_id=77,
            speaker=7,
            event=42,
            commit_tick=9,
            answer=ANSWER_YES,
        )
        equal_tick_forgery = reveal_and_confirm_account(
            anchor,
            review_tick=9,
            revealed_answer=ANSWER_YES,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        # Mutant 1: weakening strict commit_tick < review_tick to <= admits equal-tick forgery
        mutant1_admits = equal_tick_forgery.commit_tick <= equal_tick_forgery.review_tick
        self.assertTrue(mutant1_admits)
        self.assertIsNone(
            unseal_attribution(
                "M-ORB-PAD", 7, 42, equal_tick_forgery, anchor=anchor
            )
        )

        # Mutant 2: mapping noticedLater -> False instead of None admits retrospective testimony
        retro_anchor = seal_pre_review_account(
            arm="C-RIM-FRESH",
            block_id=78,
            speaker=7,
            event=42,
            commit_tick=3,
            answer=ANSWER_NOTICED_LATER,
        )
        retro_rec = reveal_and_confirm_account(
            retro_anchor,
            review_tick=9,
            revealed_answer=ANSWER_NOTICED_LATER,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        mutant2_admits = retro_rec.answer in VALID_ANSWERS
        self.assertTrue(mutant2_admits)
        self.assertIsNone(
            unseal_attribution(
                "C-RIM-FRESH", 7, 42, retro_rec, anchor=retro_anchor
            )
        )

        # Mutant 3: skipping HMAC reveal check admits swapped answer after commitment
        clean_anchor = seal_pre_review_account(
            arm="M-ORB-PAD",
            block_id=79,
            speaker=7,
            event=42,
            commit_tick=3,
            answer=ANSWER_YES,
        )
        swapped_rec = reveal_and_confirm_account(
            clean_anchor,
            review_tick=9,
            revealed_answer=ANSWER_NO,
            sealed_before_review=True,
            confirmed_at_readback=True,
        )
        mutant3_admits = seal_gate_flags(
            7, 42, 7, 42, 3, 9, True, True, True
        )
        self.assertTrue(mutant3_admits)
        self.assertIsNone(
            unseal_attribution(
                "M-ORB-PAD", 7, 42, swapped_rec, anchor=clean_anchor
            )
        )

        # Mutant 4: checking only recorded_slots == len(outcomes) without issued_slots admits AB-PHYS-09 drop
        dropped_blk = ScheduledTrialBlock(
            4,
            2,
            (-1, 1),
            (SlotOutcomeRecord(0, True, None), SlotOutcomeRecord(2, True, None)),
        )
        mutant4_admits = dropped_blk.recorded_slots == len(dropped_blk.outcomes)
        self.assertTrue(mutant4_admits)
        self.assertFalse(postselection_free_block(dropped_blk))

        # Mutant 5: checking only marginal sums sum_A == 0 and sum_B == 0 misses AB-PHYS-13 shared-sign attack
        shared_sign = ((6, 2), (-6, -2), (6, 2), (-6, -2))
        _, sa, sb, _, _ = pair_residual_moments(shared_sign)
        mutant5_admits = sa == 0 and sb == 0
        self.assertTrue(mutant5_admits)
        self.assertFalse(paired_zero_cov(shared_sign))

        # Mutant 6: checking only forecast_tick < shift_tick without early_cue_count == 0 misses SD-04B leak
        shift_plan = ((0, 10), (1, 20), (2, 20), (3, 10))
        leaky_rows = tuple((i, s_t, 5, s_t, 4) for i, s_t in shift_plan)
        mutant6_admits = all(f_t < s_t for _, s_t, f_t, _, _ in leaky_rows)
        self.assertTrue(mutant6_admits)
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

        # Also guard against bare return or skipTest inside test_* methods (AB-PHEN-12)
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

    def test_receipt_binding_when_present(self) -> None:
        verify_receipt_file(_DEFAULT_RECEIPT_PATH)

    def test_write_receipt_custom_path_with_stale_default(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            tmp_root = Path(tmp_dir)
            stale_path = tmp_root / "stale_default.json"
            stale_path.write_text('{"status": "BROKEN"}\n', encoding="utf-8", newline="\n")
            custom_out = tmp_root / "custom_m5_receipt.json"
            written = write_receipt(custom_out, verbosity=0)
            self.assertEqual(written["status"], "PASS")
            self.assertEqual(written["generation_tests_run"], 12)
            self.assertEqual(written["generation_tests_passed"], 12)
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
