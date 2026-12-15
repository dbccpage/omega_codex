"""
--- yaml
title: capability_gate
file_name: capability_gate.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import logging
from typing import Any

from .config import DB_HOST, DB_NAME, DB_PASSWORD, DB_PORT, DB_USER

logger = logging.getLogger(__name__)


def check_verification_status(transition_id: str | None) -> None:
    """Raise PermissionError if transition_id is not verified in events.event_spine.

    If transition_id is None, no check is performed (caller not in gated context).
    Fail-closed: tentative or quarantine raises.
    """
    if not transition_id:
        return
    try:
        import psycopg

        conn = psycopg.connect(
            host=DB_HOST,
            port=int(DB_PORT),
            dbname=DB_NAME,
            user=DB_USER,
            password=DB_PASSWORD,
        )
        try:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    SELECT verification_status
                    FROM events.event_spine
                    WHERE transition_id = %s::uuid
                    ORDER BY created_at DESC
                    LIMIT 1
                    """,
                    (transition_id,),
                )
                row = cur.fetchone()
        finally:
            conn.close()
    except Exception as e:
        logger.warning("capability_gate_check_failed", extra={"transition_id": transition_id, "error": str(e)}, exc_info=True)
        raise PermissionError(f"Capability gate check failed: {e}") from e

    if row is None:
        raise PermissionError(
            f"Action blocked: no event_spine row for transition_id {transition_id} (verification incomplete)."
        )
    status: Any = row[0]
    if status != "verified":
        raise PermissionError(
            f"Action blocked: verification status is '{status}' for transition_id {transition_id}. Required: verified."
        )
