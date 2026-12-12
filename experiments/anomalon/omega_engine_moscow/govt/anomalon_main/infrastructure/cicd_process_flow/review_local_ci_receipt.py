"""Bounded receipt parsing, digests, and presentation."""

from __future__ import annotations

import hashlib
from collections.abc import Callable
from pathlib import Path

from omega_engine_operations.domain import cicd as protocol
from omega_engine_operations.infrastructure.cicd.serialization import (
    canonical_candidate_manifest_sha256,
    canonical_local_ci_json_bytes,
)

from .review_contracts import (
    _RECEIPT_DIGEST_LINE,
    _RESULTS_DIGEST_LINE,
    MAX_CAPTURE_BYTES,
    BoundedProcessResult,
    ReviewRefusal,
)


def parse_external_results_digest(stdout: str) -> str:
    tagged = [line for line in stdout.splitlines() if "OMEGA_LOCAL_CI_RESULTS_SHA256=" in line]
    if len(tagged) != 1:
        raise ReviewRefusal(
            "RESULTS_DIGEST_AMBIGUOUS", f"expected one results-digest line, observed {len(tagged)}"
        )
    match = _RESULTS_DIGEST_LINE.fullmatch(tagged[0])
    if match is None:
        raise ReviewRefusal("RESULTS_DIGEST_MALFORMED", "results-digest line is not canonical")
    return match.group(1)


def parse_external_receipt_digest(stdout: str) -> str:
    tagged = [line for line in stdout.splitlines() if "OMEGA_LOCAL_CI_RECEIPT_SHA256=" in line]
    if len(tagged) != 1:
        raise ReviewRefusal(
            "RECEIPT_DIGEST_AMBIGUOUS", f"expected one receipt-digest line, observed {len(tagged)}"
        )
    match = _RECEIPT_DIGEST_LINE.fullmatch(tagged[0])
    if match is None:
        raise ReviewRefusal("RECEIPT_DIGEST_MALFORMED", "receipt-digest line is not canonical")
    return match.group(1)


def read_receipt_buffer_once(path: Path, *, deadline: float, clock: Callable[[], float]) -> bytes:
    if clock() >= deadline:
        raise ReviewRefusal(
            "TRUSTED_VERIFICATION_TIMEOUT",
            "verification deadline elapsed before parent receipt read",
        )
    try:
        with path.open("rb") as stream:
            data = stream.read(protocol.MAX_RECEIPT_BYTES + 1)
    except OSError as error:
        raise ReviewRefusal(
            "CURRENT_RECEIPT_UNREADABLE", f"parent receipt read failed: {error}"
        ) from error
    if clock() >= deadline:
        raise ReviewRefusal(
            "TRUSTED_VERIFICATION_TIMEOUT",
            "verification deadline elapsed during parent receipt read",
        )
    if len(data) > protocol.MAX_RECEIPT_BYTES:
        raise ReviewRefusal(
            "CURRENT_RECEIPT_OVERSIZED", f"receipt exceeds {protocol.MAX_RECEIPT_BYTES} bytes"
        )
    return data


def receipt_summary(receipt: protocol.LocalCiExecutionReceiptV3) -> dict[str, object]:
    canonical_bytes = canonical_local_ci_json_bytes(receipt)
    return {
        "schema": receipt.schema_id,
        "expected_head": receipt.expected_head,
        "observed_head_before": receipt.observed_head_before,
        "observed_head_after": receipt.observed_head_after,
        "expected_main": receipt.expected_main,
        "observed_main_before": receipt.observed_main_before,
        "observed_main_after": receipt.observed_main_after,
        "nonce": receipt.nonce,
        "gate_catalog_sha256": receipt.gate_catalog_sha256,
        "candidate_manifest_sha256": canonical_candidate_manifest_sha256(
            receipt.candidate_manifest
        ),
        "evaluator_anchors": [
            anchor.model_dump(mode="json", by_alias=True) for anchor in receipt.evaluator_anchors
        ],
        "results_sha256": receipt.results_sha256,
        "receipt_sha256": hashlib.sha256(canonical_bytes).hexdigest(),
        "verdict": receipt.verdict.value,
        "advisory_findings": len(receipt.advisory_findings),
        "quarantine_residuals": len(receipt.quarantine_residuals),
    }


def child_refusal(stage: str, result: BoundedProcessResult) -> ReviewRefusal | None:
    if result.timed_out:
        return ReviewRefusal("CHILD_TIMEOUT", f"{stage} exceeded its phase deadline")
    if result.overflow_stream:
        return ReviewRefusal(
            "CHILD_OUTPUT_OVERFLOW",
            f"{stage} exceeded {MAX_CAPTURE_BYTES} bytes on {result.overflow_stream}",
        )
    if result.returncode != 0:
        diagnostic = result.stderr or result.stdout
        if len(diagnostic) > 800:
            # Preserve the final required-gate refusal as well as the first
            # advisory traceback; middle truncation never changes admission.
            diagnostic = diagnostic[:400] + "\n[diagnostic middle omitted]\n" + diagnostic[-400:]
        return ReviewRefusal(
            "CHILD_EXIT_NONZERO",
            f"{stage} exited {result.returncode}: {diagnostic}",
        )
    return None
