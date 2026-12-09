"""Consume source-bound native reports with a durable, precharged episode cap.

Mathematics stays in omega_wdp/category_theory. The application retains the
original request, checks source custody, and asks the host to replay the entire
candidate including the original global task. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any, Protocol

from anomalon.omega_engine.operations.domain.rop.result import Err, Ok, Refusal, Result


class NativeReportPort(Protocol):
    def evaluate(self, request: Mapping[str, Any]) -> Result[Mapping[str, Any], Refusal]: ...

    def replay(
        self, request: Mapping[str, Any], candidate: Mapping[str, Any]
    ) -> Result[Mapping[str, Any], Refusal]: ...


class EpisodeBudgetPort(Protocol):
    def reserve(
        self, episode: str, request_sha256: str, allowance: int
    ) -> Result[int, Refusal]: ...


def _refuse(code: str, message: str) -> Err:
    return Err(Refusal(code=code, message=message, locus=__name__))


def _body(outcome: Result[Mapping[str, Any], Refusal]) -> Result[Mapping[str, Any], Refusal]:
    if isinstance(outcome, Err):
        return outcome
    value = outcome.value
    if value.get("success") is not True or not isinstance(value.get("result"), Mapping):
        return _refuse("GENESIS_NATIVE_REFUSAL", str(value.get("error", "invalid outcome")))
    return Ok(value["result"])


def _retain(request: Mapping[str, Any], source: bytes) -> Result[dict[str, Any], Refusal]:
    try:
        # Separate custody from mutable caller dictionaries before either call.
        raw = json.dumps(request, sort_keys=True, separators=(",", ":"), allow_nan=False)
        if len(raw.encode()) > 60_000:
            return _refuse("GENESIS_REQUEST_SIZE", "request exceeds application allowance")
        retained = json.loads(raw)
    except (TypeError, ValueError):
        return _refuse("GENESIS_REQUEST", "request is not finite JSON")
    if type(source) is not bytes or hashlib.sha256(source).hexdigest() != retained.get(
        "source_sha256"
    ):
        return _refuse("GENESIS_SOURCE", "actual original-source bytes differ from the request pin")
    return Ok(retained)


@dataclass(frozen=True)
class GenesisReportService:
    host: NativeReportPort
    budget: EpisodeBudgetPort

    def replay(
        self, request: Mapping[str, Any], candidate: Mapping[str, Any], *, source: bytes
    ) -> Result[Mapping[str, Any], Refusal]:
        retained = _retain(request, source)
        if isinstance(retained, Err):
            return retained
        checked = _body(self.host.replay(retained.value, candidate))
        if isinstance(checked, Err):
            return checked
        if (
            checked.value.get("schema_version") != "omega.genesis.report-replay.v1"
            or checked.value.get("verified") is not True
            or checked.value.get("authority_effect") != "None"
            or checked.value.get("request_sha256") != candidate.get("request_sha256")
        ):
            return _refuse("GENESIS_REPLAY_BINDING", "native replay did not bind this candidate")
        return checked

    def run(
        self, episode: str, request: Mapping[str, Any], *, source: bytes, allowance: int
    ) -> Result[Mapping[str, Any], Refusal]:
        retained = _retain(request, source)
        if isinstance(retained, Err):
            return retained
        raw = json.dumps(retained.value, sort_keys=True, separators=(",", ":")).encode()
        commitment = hashlib.sha256(b"omega.oeos.genesis-episode.v1\0" + raw).hexdigest()
        charged = self.budget.reserve(episode, commitment, allowance)
        if isinstance(charged, Err):
            return charged
        # Charge BEFORE starting either process. A crash, timeout, bad source pin
        # at the compiled boundary, or failed replay never refunds this attempt.
        candidate = _body(self.host.evaluate(retained.value))
        if isinstance(candidate, Err):
            return candidate
        checked = self.replay(retained.value, candidate.value, source=source)
        if isinstance(checked, Err):
            return checked
        return Ok(
            {"episode": episode, "consumed_attempts": charged.value, "result": candidate.value}
        )
