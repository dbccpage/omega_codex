"""
--- yaml
title: crystallizer_handlers
file_name: crystallizer_handlers.py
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
from typing import Any

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..crystallizer import Crystallizer
from ..database import get_db_connection
from ..errors import error_response, internal_error, required_field_error
from ..event_spine import get_event_spine, make_event

logger = logging.getLogger(__name__)


def _run_crystallizer_scan_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for crystallizer scan, returning a Result."""
    log_entries = arguments.get("log_entries", [])
    threshold = arguments.get("threshold", 5)
    dry_run = arguments.get("dry_run", False)

    if not log_entries:
        return Err("log_entries is required")

    crystallizer = Crystallizer(threshold=threshold)
    patterns = crystallizer.detect_patterns(log_entries)

    if not patterns:
        return Ok({"patterns_detected": 0, "upserted": 0, "newly_crystallized": 0, "dry_run": dry_run})

    if dry_run:
        scan_result = {
            "dry_run": True,
            "patterns_detected": len(patterns),
            "patterns": [
                {
                    "pattern_hash": p.pattern_hash[:16] + "...",
                    "resolution_text": p.resolution_text[:100],
                    "count": p.occurrence_count,
                }
                for p in patterns
            ],
        }
        # Emit event even for dry runs
        spine = get_event_spine()
        spine.emit_fire_and_forget(
            make_event(
                "invoke",
                "run_crystallizer_scan",
                details={"dry_run": True, "patterns_detected": len(patterns)},
            )
        )
        return Ok(scan_result)

    # Upsert to DB
    conn = None
    try:
        conn = get_db_connection()
        upsert_stmts = crystallizer.upsert_patterns_sql(patterns)
        upserted_rows = []
        with conn.cursor() as cur:
            for sql, params in upsert_stmts:
                cur.execute(sql, params)
                row = cur.fetchone()
                if row:
                    upserted_rows.append(
                        {
                            "id": row[0],
                            "pattern_hash": row[1],
                            "occurrence_count": row[2],
                            "crystallized_at": row[3].isoformat() if row[3] else None,
                        }
                    )

            # Crystallize patterns exceeding threshold
            cryst_sql, cryst_params = crystallizer.crystallize_sql()
            cur.execute(cryst_sql, cryst_params)
            newly_crystallized = cur.fetchall()
        conn.commit()

        crystallized_list = [
            {
                "id": r[0],
                "pattern_hash": r[1],
                "resolution_text": r[2][:100],
                "occurrence_count": r[3],
            }
            for r in newly_crystallized
        ]

        scan_result = {
            "patterns_detected": len(patterns),
            "upserted": len(upserted_rows),
            "newly_crystallized": len(crystallized_list),
            "crystallized": crystallized_list,
            "dry_run": False,
        }

        # Emit event
        spine = get_event_spine()
        spine.emit_fire_and_forget(
            make_event(
                "complete",
                "run_crystallizer_scan",
                details={
                    "patterns_detected": len(patterns),
                    "upserted": len(upserted_rows),
                    "newly_crystallized": len(crystallized_list),
                },
            )
        )

        return Ok(scan_result)
    except Exception as e:
        logger.exception("Crystallizer scan failed")
        return Err(f"Crystallizer scan failed: {e}")
    finally:
        if conn is not None:
            try:
                conn.close()
            except Exception as exc:
                logger.warning("Crystallizer handler: failed to close DB connection: %s", exc)


def run_crystallizer_scan(
    *,
    log_entries: list[str] | None = None,
    threshold: int = 5,
    dry_run: bool = False,
    sprint_id: int | None = None,
) -> dict[str, Any]:
    """Public synchronous wrapper for crystallizer scan.

    This is the function imported by sprint-retrospective and other
    non-MCP callers that need batch signal extraction.

    Args:
        log_entries: List of log/execution-log strings to scan.
        threshold: Minimum occurrences before crystallization.
        dry_run: If True, detect patterns but skip DB writes.
        sprint_id: Optional sprint identifier (currently unused, reserved).

    Returns:
        Dict with keys ``patterns_detected``, ``upserted`` (or 0 on dry-run),
        ``newly_crystallized``, and ``dry_run``.
        On error returns dict with ``error`` key.
    """
    arguments: dict[str, Any] = {
        "log_entries": log_entries or [],
        "threshold": threshold,
        "dry_run": dry_run,
    }
    result = _run_crystallizer_scan_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return {"error": result.error, "patterns_detected": 0, "upserted": 0, "newly_crystallized": 0}


async def handle_run_crystallizer_scan(arguments: dict[str, Any]) -> list[TextContent]:
    """Scan execution logs for patterns, upsert to DB, crystallize if threshold met."""
    result = _run_crystallizer_scan_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2, default=str))]
    if result.error == "log_entries is required":
        return error_response(required_field_error("log_entries"))
    return error_response(internal_error(result.error))


def _get_crystallized_constants_logic() -> Result[dict, str]:
    """Core logic for fetching crystallized constants, returning a Result."""
    crystallizer = Crystallizer()
    sql, params = crystallizer.get_crystallized_sql()

    conn = None
    try:
        conn = get_db_connection()
        with conn.cursor() as cur:
            cur.execute(sql, params)
            rows = cur.fetchall()

        constants = []
        for row in rows:
            constants.append(
                {
                    "id": row[0],
                    "pattern_hash": row[1],
                    "resolution_text": row[2],
                    "occurrence_count": row[3],
                    "first_seen": row[4].isoformat() if row[4] else None,
                    "last_seen": row[5].isoformat() if row[5] else None,
                    "crystallized_at": row[6].isoformat() if row[6] else None,
                }
            )

        return Ok({"count": len(constants), "constants": constants})
    except Exception as e:
        logger.exception("Failed to fetch crystallized constants")
        return Err(f"Failed to fetch crystallized constants: {e}")
    finally:
        if conn is not None:
            try:
                conn.close()
            except Exception as exc:
                logger.warning("Crystallizer handler: failed to close DB connection: %s", exc)


async def handle_get_crystallized_constants(arguments: dict[str, Any]) -> list[TextContent]:
    """Fetch all crystallized patterns (constants)."""
    result = _get_crystallized_constants_logic()
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2, default=str))]
    return error_response(internal_error(result.error))


# ========== Sprint 148: Crystallization Watchdog Handlers ==========


def _crystallize_scan_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for crystallize scan, returning a Result.

    ABSORBED: CrystallizationWatchdog → OmegaEngine.measure_crystallization()
    """
    from pathlib import Path

    from anomalon_kernel.omega_py.omega_engine.python.omega_engine import OmegaEngine

    dry_run = arguments.get("dry_run", False)

    try:
        omega = OmegaEngine()
        # Run a classify scan to find Python files, then measure crystallization
        result = omega.classify(file_filter="*.py", max_files=50)

        # Build candidate-like output from violations and crystallization status
        return Ok(
            {
                "candidates_found": 0,  # Watchdog candidate scanning removed
                "mature_count": 0,
                "crystalline_count": 0,
                "dry_run": dry_run,
                "omega_verdict": result.verdict.value,
                "omega_violations": len(result.violations),
                "note": "CrystallizationWatchdog absorbed into OmegaEngine.measure_crystallization()",
            }
        )
    except Exception as e:
        logger.exception("Crystallize scan failed")
        return Err(f"Crystallize scan failed: {e}")


async def handle_crystallize_scan(arguments: dict[str, Any]) -> list[TextContent]:
    """Scan EventSpine for mature Lambda kernels ready for lifting."""
    result = _crystallize_scan_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2))]
    return error_response(internal_error(result.error))


def _crystallize_lift_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for crystallize lift, returning a Result.

    ABSORBED: CrystallizationWatchdog.lift() → OmegaEngine.measure_crystallization()
    """
    from pathlib import Path

    from anomalon_kernel.omega_py.omega_engine.python.omega_engine import OmegaEngine

    lambda_id = arguments.get("lambda_id")
    touch_count = arguments.get("touch_count")
    file_path = arguments.get("file_path")

    if not lambda_id:
        return Err("lambda_id is required")
    if touch_count is None:
        return Err("touch_count is required")
    if not file_path:
        return Err("file_path is required")

    try:
        omega = OmegaEngine()
        cryst_result = omega.measure_crystallization(
            artifact_path=Path(file_path),
            touch_count=touch_count,
        )

        if cryst_result.is_ok:
            data = cryst_result.value
            return Ok(
                {
                    "lifted": data["status"] in ("mature", "crystalline"),
                    "lambda_id": lambda_id,
                    "status": data["status"],
                    "verdict": data["verdict"],
                    "touch_count": touch_count,
                    "message": f"Crystallization status: {data['status']}",
                }
            )
        else:
            return Ok(
                {
                    "lifted": False,
                    "lambda_id": lambda_id,
                    "error": cryst_result.error,
                }
            )
    except Exception as e:
        logger.exception("Crystallize lift failed")
        return Err(f"Crystallize lift failed: {e}")


async def handle_crystallize_lift(arguments: dict[str, Any]) -> list[TextContent]:
    """Lift a mature Lambda prototype into a Sovereign Engine."""
    result = _crystallize_lift_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2))]
    # Check for required field errors
    for field in ("lambda_id", "touch_count", "file_path"):
        if result.error == f"{field} is required":
            return error_response(required_field_error(field))
    return error_response(internal_error(result.error))
