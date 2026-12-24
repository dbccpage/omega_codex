"""
--- yaml
title: blob_preflight
file_name: blob_preflight.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---

BLOB connectivity pre-flight check for sprint execution.

Provides a soft-gate check that warns if PostgreSQL / BLOB tools are
unavailable, without blocking sprint execution.

Usage::

    from anomalon_kernel.infrastructure.blob_preflight import check_blob_readiness

    result = check_blob_readiness()
    if not result.is_ready:
        logger.warning("blob_tools_unavailable", reason=result.reason)
"""

from __future__ import annotations

import socket
from dataclasses import dataclass
from typing import Final

import structlog

logger: Final = structlog.get_logger(__name__)

_DEFAULT_PG_HOST: Final[str] = "localhost"
_DEFAULT_PG_PORT: Final[int] = 5432
_CONNECT_TIMEOUT_SECONDS: Final[float] = 2.0


@dataclass(frozen=True, slots=True)
class BlobReadinessResult:
    """Result of a BLOB connectivity pre-flight check.

    Attributes
    ----------
    is_ready:
        True if PostgreSQL is reachable and BLOB tools should work.
    pg_reachable:
        True if a TCP connection to the PostgreSQL port succeeded.
    reason:
        Human-readable status message.
    """

    is_ready: bool
    pg_reachable: bool
    reason: str


def check_blob_readiness(
    host: str = _DEFAULT_PG_HOST,
    port: int = _DEFAULT_PG_PORT,
    timeout: float = _CONNECT_TIMEOUT_SECONDS,
) -> BlobReadinessResult:
    """Check if PostgreSQL is reachable via TCP socket.

    This is a **soft gate** — sprint execution may proceed even if this
    returns ``is_ready=False``.  The intent is to surface BLOB tracking
    gaps early so they can be documented in the kickoff.

    Parameters
    ----------
    host:
        PostgreSQL hostname.  Defaults to ``localhost``.
    port:
        PostgreSQL port.  Defaults to ``5432``.
    timeout:
        TCP connection timeout in seconds.  Defaults to ``2.0``.

    Returns
    -------
    BlobReadinessResult:
        Structured result with readiness status and reason.
    """
    try:
        sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        sock.settimeout(timeout)
        sock.connect((host, port))
        sock.close()

        logger.info(
            "blob_preflight_passed",
            host=host,
            port=port,
        )
        return BlobReadinessResult(
            is_ready=True,
            pg_reachable=True,
            reason=f"PostgreSQL reachable at {host}:{port}",
        )

    except (OSError, ConnectionRefusedError, TimeoutError) as exc:
        logger.warning(
            "blob_preflight_failed",
            host=host,
            port=port,
            error=str(exc),
        )
        return BlobReadinessResult(
            is_ready=False,
            pg_reachable=False,
            reason=f"PostgreSQL unreachable at {host}:{port}: {exc}",
        )


__all__ = ["BlobReadinessResult", "check_blob_readiness"]
