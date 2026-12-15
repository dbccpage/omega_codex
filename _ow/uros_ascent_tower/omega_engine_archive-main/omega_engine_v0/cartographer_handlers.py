"""
--- yaml
title: cartographer_handlers
file_name: cartographer_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import json
import logging
from dataclasses import asdict
from pathlib import Path
from typing import Any

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..cartographer_core import (
    CongruenceResult,
    validate_blob_integrity,
    validate_l1,
    validate_l2,
    validate_l3,
)
from ..event_spine import get_event_spine, make_event

logger = logging.getLogger(__name__)


def _validate_blob_congruence_logic(arguments: dict[str, Any]) -> Result[dict[str, Any], str]:
    """Core logic for blob congruence validation, returning a Result."""
    levels: list[int] = arguments.get("levels", [1, 2, 3])
    include_blob_integrity: bool = arguments.get("include_blob_integrity", False)
    blob_data: dict[str, Any] = arguments.get("blob_data", {})
    base_path_str: str | None = arguments.get("base_path")

    # Resolve base path -- default to repo root
    repo_root = Path(__file__).resolve().parent.parent.parent.parent
    base_path = Path(base_path_str) if base_path_str else repo_root

    try:
        # If include_blob_integrity is set and we have blob_data, use the integrated
        # validate_blob_integrity function directly.
        if include_blob_integrity and blob_data:
            db_conn = _get_db_connection_safe()
            try:
                validation_result = validate_blob_integrity(blob_data, base_path=base_path, db_connection=db_conn)
            finally:
                if db_conn is not None:
                    try:
                        db_conn.close()
                    except Exception as exc:
                        logger.debug("Cartographer handler: cleanup - failed to close DB connection: %s", exc)

            payload = _result_to_dict(validation_result)
            _emit_event(payload)
            return Ok(payload)

        # Otherwise run individual levels as requested
        outputs_produced: list[str] = blob_data.get("outputs_produced", [])
        db_claims: list[dict[str, Any]] = blob_data.get("db_claims", [])

        validation_result = CongruenceResult()

        if 1 in levels and outputs_produced:
            l1_checks, l1_pass, l1_failures = validate_l1(outputs_produced, base_path=base_path)
            validation_result.l1_checks = l1_checks
            validation_result.l1_pass = l1_pass
            validation_result.failures.extend(l1_failures)

        if 2 in levels and outputs_produced:
            l2_checks, l2_pass, l2_failures = validate_l2(outputs_produced, base_path=base_path)
            validation_result.l2_checks = l2_checks
            validation_result.l2_pass = l2_pass
            validation_result.failures.extend(l2_failures)

        if 3 in levels and db_claims:
            db_conn = _get_db_connection_safe()
            try:
                l3_checks, l3_pass, l3_failures = validate_l3(db_claims, db_connection=db_conn)
            finally:
                if db_conn is not None:
                    try:
                        db_conn.close()
                    except Exception as exc:
                        logger.debug("Cartographer handler: cleanup - failed to close DB connection: %s", exc)
            validation_result.l3_checks = l3_checks
            validation_result.l3_pass = l3_pass
            validation_result.failures.extend(l3_failures)

        payload = _result_to_dict(validation_result)
        _emit_event(payload)
        return Ok(payload)

    except Exception as e:
        return Err(f"Blob congruence validation failed: {e}")


async def handle_validate_blob_congruence(arguments: dict[str, Any]) -> list[TextContent]:
    """Run cartographer congruence validation (L1-L3) on BLOB data."""
    result = _validate_blob_congruence_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2, default=str))]
    return [TextContent(type="text", text=f"Error: {result.error}")]


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _get_db_connection_safe() -> Any | None:
    """Attempt to get a DB connection; return None on failure."""
    try:
        from ..database import get_db_connection

        return get_db_connection()
    except Exception as exc:
        logger.warning("Cartographer handler: DB connection unavailable: %s", exc)
        return None


def _result_to_dict(result: Any) -> dict[str, Any]:
    """Convert a CongruenceResult to a JSON-safe dict."""
    failures_list = [asdict(f) for f in result.failures]
    return {
        "l1_checks": result.l1_checks,
        "l1_pass": result.l1_pass,
        "l2_checks": result.l2_checks,
        "l2_pass": result.l2_pass,
        "l3_checks": result.l3_checks,
        "l3_pass": result.l3_pass,
        "total_checks": result.total_checks,
        "total_pass": result.total_pass,
        "score": result.score,
        "failures": failures_list,
    }


def _emit_event(payload: dict[str, Any]) -> None:
    """Fire-and-forget Event Spine emission."""
    try:
        spine = get_event_spine()
        event = make_event(
            event_type="invoke",
            subject_id="validate_blob_congruence",
            subject_type="tool",
            severity="INFO",
            details={
                "score": payload.get("score"),
                "total_checks": payload.get("total_checks"),
                "total_pass": payload.get("total_pass"),
                "failure_count": len(payload.get("failures", [])),
            },
        )
        spine.emit_fire_and_forget(event)
    except Exception as exc:
        logger.warning("Cartographer handler: Event Spine emit failed (non-fatal): %s", exc)
