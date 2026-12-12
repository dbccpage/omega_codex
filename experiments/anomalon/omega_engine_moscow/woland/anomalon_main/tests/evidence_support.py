"""Deterministic evidence doubles for Woland gate tests.

These doubles produce typed evidence only. ``CannedL1Host`` returns one fixed
native payload so the adapter's certificate handling can be exercised without
the Rust binary; ``StaticChecker`` returns one fixed verdict bound to the exact
candidate bytes it is shown. Neither computes anything that a test then treats
as mathematics.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction
from typing import Any

from omega_engine_operations.domain.rop.result import Ok, Refusal, Result
from omega_engine_woland.domain.evidence import (
    CandidateCheckV1,
    CheckerVerdict,
    MeasurementStatus,
    ObstructionMeasurementV1,
    sha256_ref,
)
from omega_engine_woland.domain.stage_contracts import CandidateProposalV1

CHECKER_RECEIPT = b'{"checker":"exact_checker","verdict":"ACCEPTED","case":"fixture"}'


class CannedL1Host:
    """A native host double that answers L1 solves with fixed payloads.

    ``also`` maps an edge count to a further ``(phi1, residual, dual)`` or
    ``(phi1, residual, dual, alpha)`` answer, so a test can state the certified
    optimum of a lifted carrier as well. ``alpha`` (the gauge) defaults to all
    zeros over the carrier's nodes, i.e. residual == omega.
    """

    def __init__(
        self,
        *,
        phi1: str,
        residual: Sequence[str],
        dual: Sequence[str],
        alpha: Sequence[str] | None = None,
        certificate_verified: Any = True,
        success: bool = True,
        also: Mapping[int, tuple[Any, ...]] | None = None,
    ) -> None:
        self.payloads: dict[int, dict[str, Any]] = {}
        answers = [(phi1, residual, dual, alpha), *(also or {}).values()]
        for answer in answers:
            value, res, dua = answer[0], answer[1], answer[2]
            gauge = answer[3] if len(answer) > 3 else None
            self.payloads[len(res)] = {
                "alpha": None if gauge is None else list(gauge),
                "residual": list(res),
                "dual_witness": list(dua),
                "phi1": value,
                "iterations": 1,
                "certificate_verified": certificate_verified,
            }
        self.payload = self.payloads[len(residual)]
        self.success = success
        self.calls: list[tuple[Any, Any]] = []

    def exact_solve_l1_primal_dual(
        self,
        matrix_rows: Sequence[Sequence[str]],
        target: Sequence[str],
        weights: Sequence[str] | None = None,
        budget: int | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        del weights, budget
        self.calls.append((matrix_rows, list(target)))
        if not self.success:
            return Ok({"success": False, "result": None, "error": "solver error: budget exhausted"})
        payload = dict(self.payloads.get(len(target), self.payload))
        if payload["alpha"] is None:
            node_count = len(matrix_rows[0]) if matrix_rows else 0
            payload["alpha"] = ["0"] * node_count
        return Ok({"success": True, "result": payload, "error": None})


def zero_host(edge_count: int) -> CannedL1Host:
    """A certified exact-zero solution for a zero cochain on ``edge_count`` edges."""
    zeros = ["0"] * edge_count
    return CannedL1Host(phi1="0", residual=zeros, dual=zeros)


def measured(
    phi1: int | Fraction,
    gamma2: int | Fraction,
    active: Sequence[str] = (),
) -> ObstructionMeasurementV1:
    return ObstructionMeasurementV1(
        status=MeasurementStatus.MEASURED,
        backend="test_double",
        phi1=Fraction(phi1),
        gamma2=Fraction(gamma2),
        defect_count=len(active),
        active_obstructions=tuple(active),
        certificate_verified=True,
    )


def check_for(
    candidate: CandidateProposalV1,
    verdict: CheckerVerdict = CheckerVerdict.ACCEPTED,
    receipt: bytes = CHECKER_RECEIPT,
) -> CandidateCheckV1:
    """A checker verdict bound to ``candidate``'s first artifact digest."""
    if verdict is CheckerVerdict.NOT_MEASURED:
        return CandidateCheckV1(
            verdict=verdict,
            candidate_id=candidate.candidate_id,
            candidate_content_sha256=candidate.artifact_refs[0],
            checker_id="test_checker",
            reason="no checker",
        )
    return CandidateCheckV1(
        verdict=verdict,
        candidate_id=candidate.candidate_id,
        candidate_content_sha256=candidate.artifact_refs[0],
        checker_id="test_checker",
        checker_receipt_sha256=sha256_ref(receipt),
        checker_receipt_bytes=receipt,
    )


class StaticChecker:
    """A challenge-checker double: one fixed verdict, bound to the bytes it is shown."""

    def __init__(
        self,
        verdict: CheckerVerdict = CheckerVerdict.ACCEPTED,
        receipt: bytes = CHECKER_RECEIPT,
    ) -> None:
        self.verdict = verdict
        self.receipt = receipt
        self.calls: list[tuple[str, bytes]] = []

    def check_candidate(
        self,
        *,
        run_key: str,
        objective: str,
        candidate_id: str,
        candidate_bytes: bytes,
        carrier_context: Mapping[str, Any] | None,
    ) -> Result[CandidateCheckV1, Refusal]:
        del run_key, objective, carrier_context
        self.calls.append((candidate_id, candidate_bytes))
        if self.verdict is CheckerVerdict.NOT_MEASURED:
            return Ok(
                CandidateCheckV1(
                    verdict=self.verdict,
                    candidate_id=candidate_id,
                    candidate_content_sha256=sha256_ref(candidate_bytes),
                    checker_id="static_checker",
                    reason="static double",
                )
            )
        return Ok(
            CandidateCheckV1(
                verdict=self.verdict,
                candidate_id=candidate_id,
                candidate_content_sha256=sha256_ref(candidate_bytes),
                checker_id="static_checker",
                checker_receipt_sha256=sha256_ref(self.receipt),
                checker_receipt_bytes=self.receipt,
            )
        )


NON_BLOCKING_CRITIQUE = (
    "Scripted critique: no counterexample found in the bounded search.\n"
    '```critique\n{"blocking": false, "counterexample": null}\n```'
)


def scripted_executor(request: Any) -> str:
    """A live-seat double (not the canned fixture): fixed replies per seat role.

    Used where a test needs non-fixture seats, because fixture seats can never
    authorize. It is still deterministic and makes no model or network call.
    """
    if request.seat_id == "seat_koroviev":
        return NON_BLOCKING_CRITIQUE
    if request.seat_id == "seat_begemot":
        return "A bounded candidate answer produced by the scripted seat."
    return "Scripted seat note."


__all__ = [
    "CHECKER_RECEIPT",
    "NON_BLOCKING_CRITIQUE",
    "scripted_executor",
    "CannedL1Host",
    "StaticChecker",
    "check_for",
    "measured",
    "zero_host",
]
