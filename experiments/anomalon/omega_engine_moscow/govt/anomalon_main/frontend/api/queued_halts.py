"""Host-configured transport for signed queued halt warrants. AuthorityEffect: None."""

from __future__ import annotations

import hmac
import json
import sqlite3
from dataclasses import dataclass, field

from fastapi import APIRouter, HTTPException, Request
from fastapi.responses import JSONResponse
from fastapi.routing import APIRoute
from starlette.concurrency import run_in_threadpool

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_warrant import (
    QueuedHaltRequest,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.storage.schema_totality import SchemaContractError
from omega_engine_governance.use_cases.blackrod_enforcement.queued_halt_workflow import (
    QueuedHaltWorkflow,
)
from omega_engine_operating_system.application import TaskStoreError
from omega_engine_operating_system.domain import TaskInvariantError

MAX_REQUEST_BYTES = 16384
_AUTH_REFUSALS = frozenset({
    "QUEUED_HALT_DELEGATION_REFUSED", "QUEUED_HALT_SCOPE_MISMATCH",
    "QUEUED_HALT_MANDATE_CHANGED", "QUEUED_HALT_NOT_YET_VALID",
    "QUEUED_HALT_EXPIRED", "QUEUED_HALT_AUTHENTICATION_FAILED",
})
_INPUT_REFUSALS = frozenset({
    "INVALID_QUEUED_HALT_REQUEST", "INVALID_QUEUED_HALT_TIME",
    "INVALID_QUEUED_HALT_JSON", "INVALID_QUEUED_HALT_REQUEST_ID",
})
_CONFLICT_REFUSALS = frozenset({
    "QUEUED_HALT_TARGET_MISMATCH", "QUEUED_HALT_TARGET_NOT_QUEUED",
    "QUEUED_HALT_REQUEST_CONFLICT", "QUEUED_HALT_INCIDENT_CONFLICT",
    "QUEUED_HALT_TASK_NOT_FOUND",
})


@dataclass(frozen=True, slots=True)
class QueuedHaltApiConfig:
    access_token: str = field(repr=False)
    workflow: QueuedHaltWorkflow

    def __post_init__(self) -> None:
        if (
            type(self.access_token) is not str or not 32 <= len(self.access_token) <= 256
            or not self.access_token.isascii() or any(c.isspace() for c in self.access_token)
        ):
            raise ValueError("Configure a 32-256 character ASCII operator token without whitespace")
        if type(self.workflow) is not QueuedHaltWorkflow:
            raise ValueError("Configure a queued halt workflow with admitted host collaborators")


def _authorize(request: Request) -> QueuedHaltApiConfig:
    config = getattr(request.app.state, "queued_halt_config", None)
    if type(config) is not QueuedHaltApiConfig:
        raise HTTPException(503, detail={"code": "QUEUED_HALT_API_UNCONFIGURED"})
    credentials = request.headers.getlist("authorization")
    if len(credentials) != 1:
        raise HTTPException(401, detail={"code": "OPERATOR_CREDENTIAL_REQUIRED"})
    scheme, separator, token = credentials[0].partition(" ")
    if not separator or scheme.lower() != "bearer" or not token:
        raise HTTPException(401, detail={"code": "OPERATOR_CREDENTIAL_REQUIRED"})
    if not hmac.compare_digest(token.encode(), config.access_token.encode()):
        raise HTTPException(403, detail={"code": "OPERATOR_CREDENTIAL_REFUSED"})
    return config


def _domain_error(code: str) -> JSONResponse:
    if code == "QUEUED_HALT_INCIDENT_NOT_FOUND":
        status = 404
    elif code == "INVALID_STORED_QUEUED_HALT_INCIDENT":
        status = 500
    elif code in _AUTH_REFUSALS:
        status = 403
    elif code in _INPUT_REFUSALS:
        status = 422
    elif code in _CONFLICT_REFUSALS:
        status = 409
    else:
        code, status = "QUEUED_HALT_UNAVAILABLE", 503
    return JSONResponse({"detail": {"code": code}}, status)


class QueuedHaltRoute(APIRoute):
    def get_route_handler(self):
        handler = super().get_route_handler()

        async def handle(request: Request):
            try:
                request.state.queued_halt_config = _authorize(request)
                if request.query_params:
                    raise HTTPException(422, detail={"code": "INVALID_QUEUED_HALT_REQUEST"})
                response = await handler(request)
            except HTTPException as exc:
                response = JSONResponse({"detail": exc.detail}, exc.status_code)
            except DomainInvariantError as exc:
                response = _domain_error(exc.code)
            except (OSError, sqlite3.Error, TaskStoreError, TaskInvariantError, SchemaContractError):
                response = JSONResponse({"detail": {"code": "QUEUED_HALT_STORAGE_UNAVAILABLE"}}, 503)
            response.headers.update({
                "Cache-Control": "no-store", "Pragma": "no-cache", "X-Content-Type-Options": "nosniff",
            })
            return response

        return handle


def _object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate field")
        result[key] = value
    return result


def _invalid_constant(value: str):
    raise ValueError("nonfinite JSON number")


def _json_media_type(value: str) -> bool:
    parts = value.split(";")
    if parts[0].strip().lower() != "application/json" or len(parts) > 2:
        return False
    if len(parts) == 1:
        return True
    name, separator, encoding = parts[1].partition("=")
    return bool(separator) and name.strip().lower() == "charset" and encoding.strip().lower() in {"utf-8", '"utf-8"'}


async def _request_record(request: Request) -> QueuedHaltRequest:
    media = request.headers.getlist("content-type")
    encodings = request.headers.getlist("content-encoding")
    if (
        len(media) != 1 or not _json_media_type(media[0])
        or (encodings and [value.strip().lower() for value in encodings] != ["identity"])
    ):
        raise HTTPException(415, detail={"code": "UNSUPPORTED_QUEUED_HALT_MEDIA"})
    body = bytearray()
    async for chunk in request.stream():
        if len(body) + len(chunk) > MAX_REQUEST_BYTES:
            raise HTTPException(413, detail={"code": "QUEUED_HALT_REQUEST_TOO_LARGE"})
        body.extend(chunk)
    try:
        payload = json.loads(body.decode("utf-8"), object_pairs_hook=_object, parse_constant=_invalid_constant)
        return QueuedHaltRequest.from_payload(payload)
    except (ValueError, TypeError, RecursionError, DomainInvariantError) as exc:
        raise HTTPException(422, detail={"code": "INVALID_QUEUED_HALT_REQUEST"}) from exc


router = APIRouter(route_class=QueuedHaltRoute)


@router.post("/api/blackrod/queued-halts")
async def request_queued_halt(request: Request) -> dict:
    warrant = await _request_record(request)
    incident = await run_in_threadpool(request.state.queued_halt_config.workflow.execute, warrant)
    return incident.to_payload()


@router.get("/api/blackrod/queued-halts/{request_id}")
def get_queued_halt(request: Request, request_id: str) -> dict:
    return request.state.queued_halt_config.workflow.get_incident(request_id).to_payload()
