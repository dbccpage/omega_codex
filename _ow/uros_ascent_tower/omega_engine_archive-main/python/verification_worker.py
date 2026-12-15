"""
--- yaml
title: verification_worker
file_name: verification_worker.py
file_location: ~/anomalon/anomalon_kernel/application/services/sentinel_service/verification_worker.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Sidecar verification worker for Sovereign Sentinel (Sprint 138, STORY-138-003).

LISTENs to PostgreSQL notification channel 'verification_queue'.
On notify, payload is event_spine row id (UUID); worker UPDATEs
events.event_spine SET verification_status = 'verified'.

Config from environment: PG_HOST, PG_PORT, PG_DB (default sdlc), PG_USER, PG_PASSWORD.
No Ripser/GUDHI/CEGAR in this stub.
"""

from __future__ import annotations

import os
import select
import sys
from typing import Any, NoReturn

from backend.logging_config import get_logger

logger = get_logger(__name__)

# Default to sdlc database where events schema lives
_DEFAULT_DB = "sdlc"


def _get_connection_params() -> dict[str, str | int]:
    """Build connection params from env (no f-string URI per [DB-URI])."""
    return {
        "host": os.getenv("PG_HOST", "localhost"),
        "port": int(os.getenv("PG_PORT", "5432")),
        "dbname": os.getenv("PG_DB", _DEFAULT_DB),
        "user": os.getenv("PG_USER", "postgres"),
        "password": os.getenv("PG_PASSWORD", "password"),
    }


def handle_job(conn: Any, event_id: str) -> None:
    """Update events.event_spine to verified for the given event id.

    Uses raw connection cursor; conn must support .cursor() and .commit().
    """
    cur = conn.cursor()
    try:
        cur.execute(
            """
            UPDATE events.event_spine
            SET verification_status = 'verified'
            WHERE id = %s::uuid
            """,
            (event_id,),
        )
        conn.commit()
        logger.info("verification_worker_updated", event_id=event_id)
    finally:
        cur.close()


def listen() -> NoReturn:
    """Listen on verification_queue and process notifies. Runs until interrupted."""
    import psycopg

    params = _get_connection_params()
    logger.info(
        "verification_worker_starting",
        host=params["host"],
        port=params["port"],
        dbname=params["dbname"],
    )
    try:
        conn = psycopg.connect(
            host=params["host"],
            port=params["port"],
            dbname=params["dbname"],
            user=params["user"],
            password=params["password"],
        )
    except Exception as e:
        logger.error("verification_worker_connect_failed", exc_info=True, error=str(e))
        sys.exit(1)

    conn.execute("LISTEN verification_queue")
    logger.info("verification_worker_listening", channel="verification_queue")

    while True:
        if select.select([conn], [], [], None) == ([], [], []):
            continue
        conn.poll()
        while conn.notifies:
            n = conn.notifies.pop(0)
            payload = n.payload
            if payload:
                try:
                    handle_job(conn, payload.strip())
                except Exception as e:
                    logger.warning(
                        "verification_worker_handle_failed",
                        payload=payload,
                        error=str(e),
                        exc_info=True,
                    )


def main() -> None:
    """Entry point for sidecar process."""
    listen()


if __name__ == "__main__":
    main()
