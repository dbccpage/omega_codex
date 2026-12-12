"""Bounded provider HTTP, run by the native host; failures stay explicitly classified.

Python opens no provider socket. Each exchange is the ``provider_http`` host action
(``omega_woland::providers::transport::relay``). Headers, keys included, travel only in
the host process's environment, never on stdin or in a request file. AuthorityEffect: None.
"""

import base64
import json
import math
import os

from omega_engine_governance.domain.ingress.limits import MAX_PROVIDER_REPLY_BYTES
from omega_engine_operating_system.adapters.rust_host.ffi import (
    RustSymbolGameHost,
    locate_host_binary,
)
from omega_engine_operations.domain.rop.result import Err
from omega_engine_woland.domain.providers.attempt import RetryClass, TransportFailure
from omega_engine_woland.domain.providers.types import ProviderError, check_reply_bytes

SECRET_HEADERS_ENV = "OMEGA_PROVIDER_SECRET_HEADERS"
# The host process outlives the HTTP timeout by this much before it is called hung.
_HOST_GRACE_SECONDS = 30
# Host refusals raised before the native process runs: nothing can have been sent.
_UNSENT_HOST_CODES = frozenset({
    "HOST_BINARY_NOT_FOUND", "HOST_REQUEST_NOT_CANONICAL",
    "HOST_REQUEST_TOO_LARGE", "HOST_RUNTIME_REQUEST_INVALID", "HOST_RUNTIME_REQUEST_TOO_LARGE",
    "RUNTIME_REQUEST_TOO_LARGE",
})


def declared_answer_schema(request):
    """The answer schema a typed PFP turn declared, before any provider projection.

    It is the ``answer`` property of the request's JSON-schema response format, or
    ``None`` when the request carries none. The relay uses it to recompute the
    envelope digest; it is never sent to the provider.
    """
    from omega_engine_woland.domain.providers.types import thaw_json

    decoding = getattr(request, "decoding", None)
    fmt = thaw_json(decoding.response_format) if decoding is not None and decoding.response_format is not None else None
    if not isinstance(fmt, dict) or fmt.get("type") != "json_schema":
        return None
    schema = (fmt.get("json_schema") or {}).get("schema")
    answer = schema.get("properties", {}).get("answer") if isinstance(schema, dict) else None
    return answer if isinstance(answer, dict) else None


def exchange(method, url, headers, body, timeout, limit, *, answer_schema=None):
    """One exchange: ``(status, at most limit + 1 reply bytes)``; raise ``TransportFailure``.

    ``body`` is the exact request bytes for POST and ``None`` for GET. ``answer_schema``
    is the declared answer schema of a typed PFP turn (see ``declared_answer_schema``).
    """
    if type(timeout) not in (int, float) or not math.isfinite(timeout) or timeout <= 0:
        raise TransportFailure("PROVIDER_TIMEOUT_INVALID", retry=RetryClass.TERMINAL, dispatch="NOT_SENT")
    if isinstance(locate_host_binary(None, RustSymbolGameHost.BINARY_NAME), Err):
        raise TransportFailure("PROVIDER_RELAY_UNAVAILABLE", retry=RetryClass.TERMINAL, dispatch="NOT_SENT")
    environ = {**os.environ, SECRET_HEADERS_ENV: json.dumps(dict(headers))}
    host = RustSymbolGameHost(timeout_seconds=timeout + _HOST_GRACE_SECONDS, process_environ=environ)
    payload = {
        "method": method, "url": url, "headers": {}, "secret_headers": True,
        "timeout_ms": max(1, math.ceil(timeout * 1000)), "max_reply_bytes": limit,
    }
    if body is not None:
        payload["body_utf8"] = bytes(body).decode("utf-8")
    if answer_schema is not None:
        payload["pfp_answer_schema"] = answer_schema
    response = host.invoke_runtime_with_file("provider_http", payload, file_action="provider_http_file")
    if isinstance(response, Err):
        if response.error.code in _UNSENT_HOST_CODES:
            raise TransportFailure("PROVIDER_RELAY_UNAVAILABLE", retry=RetryClass.TERMINAL, dispatch="NOT_SENT") from None
        raise TransportFailure("PROVIDER_TRANSPORT_OUTCOME_UNKNOWN") from None
    envelope = response.value
    if not envelope["success"]:
        # The runtime refused to dispatch, so the relay never ran. A host binary
        # built before provider_http existed answers this way: rebuild it.
        error = str(envelope.get("error") or "")
        code = ("PROVIDER_RELAY_HOST_STALE" if error.startswith("unsupported runtime action")
            else "PROVIDER_RELAY_UNAVAILABLE")
        raise TransportFailure(code, retry=RetryClass.TERMINAL, dispatch="NOT_SENT") from None
    reply = envelope["result"]
    if reply.get("refusal") is not None:
        # The relay refuses before it sends anything.
        raise TransportFailure(str(reply["refusal"].get("code")), retry=RetryClass.TERMINAL, dispatch="NOT_SENT")
    outcome = reply.get("outcome") or {}
    if outcome.get("sent") != "REPLIED" or outcome.get("read_failed") is not False:
        raise TransportFailure("PROVIDER_TRANSPORT_OUTCOME_UNKNOWN")
    status = outcome.get("status")
    if type(status) is not int:
        raise TransportFailure("PROVIDER_TRANSPORT_OUTCOME_UNKNOWN")
    return status, base64.b64decode(outcome["body_b64"], validate=True)


def get_bytes(url, headers, timeout, limit):
    """A successful GET's reply, at most ``limit + 1`` bytes; any other status fails."""
    status, raw = exchange("GET", url, headers, None, timeout, limit)
    if not 200 <= status < 300:
        raise TransportFailure(f"PROVIDER_HTTP_{status}", http_status=status,
            retry=RetryClass.TERMINAL if status in (400, 401, 403) else RetryClass.OUTCOME_UNKNOWN)
    return raw


def post_json(url, headers, body, timeout, *, answer_schema=None):
    status, raw = exchange("POST", url, headers, json.dumps(body).encode("utf-8"), timeout,
        MAX_PROVIDER_REPLY_BYTES, answer_schema=answer_schema)
    if not 200 <= status < 300:
        try:
            check_reply_bytes(raw)
        except ProviderError as exc:
            # Preserve the original oversize refusal and classification;
            # only the bounded prefix is retained, not a full-body digest.
            exc.reply_bytes = bytes(raw[:MAX_PROVIDER_REPLY_BYTES])
            exc.reply_truncated = True
            exc.http_status = status
            raise
        retry = RetryClass.TERMINAL if status in (400, 401, 403) else RetryClass.OUTCOME_UNKNOWN
        raise TransportFailure(f"PROVIDER_HTTP_{status}", retry=retry,
            reply_bytes=bytes(raw), http_status=status, dispatch="REPLIED") from None
    check_reply_bytes(raw)
    return raw
