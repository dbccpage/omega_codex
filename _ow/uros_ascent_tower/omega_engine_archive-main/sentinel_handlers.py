"""
--- yaml
title: sentinel_handlers
file_name: sentinel_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Sentinel handlers for MCP server.

Sprint 105-0: STORY-105-0-001
Provides tools for sentinel operations: observations, alerts, enforcement, calibration.
"""

import json
from typing import Any

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..database import get_db_connection


def _list_observations_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for listing sentinel observations, returning a Result."""
    observation_type = arguments.get("observation_type")
    subject_type = arguments.get("subject_type")
    subject_id = arguments.get("subject_id")
    severity = arguments.get("severity")
    hours_back = arguments.get("hours_back", 24)
    limit = arguments.get("limit", 50)

    query = """
        SELECT observation_id, observed_at, observation_type, subject_type,
               subject_id, severity, details
        FROM sentinel.observations
        WHERE observed_at >= NOW() - INTERVAL '%s hours'
    """
    params = [hours_back]

    if observation_type:
        query += " AND observation_type = %s"
        params.append(observation_type)
    if subject_type:
        query += " AND subject_type = %s"
        params.append(subject_type)
    if subject_id:
        query += " AND subject_id = %s"
        params.append(subject_id)
    if severity:
        query += " AND severity = %s"
        params.append(severity)

    query += " ORDER BY observed_at DESC LIMIT %s"
    params.append(limit)

    try:
        conn = get_db_connection()
        with conn.cursor() as cur:
            cur.execute(query, params)
            rows = cur.fetchall()
        conn.close()

        observations = []
        for row in rows:
            observations.append(
                {
                    "observation_id": row[0],
                    "observed_at": row[1].isoformat() if row[1] else None,
                    "observation_type": row[2],
                    "subject_type": row[3],
                    "subject_id": row[4],
                    "severity": row[5],
                    "details": row[6],
                }
            )

        return Ok({"count": len(observations), "observations": observations})
    except Exception as e:
        return Err(f"Error querying observations: {e}")


async def handle_sentinel_list_observations(arguments: dict[str, Any]) -> list[TextContent]:
    """List observations from sentinel schema with optional filters."""
    result = _list_observations_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2, default=str))]
    return [TextContent(type="text", text=result.error)]


def _raise_alert_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for raising a sentinel alert, returning a Result."""
    alert_type = arguments.get("alert_type")
    severity = arguments.get("severity", "WARNING")
    subject_id = arguments.get("subject_id")
    message = arguments.get("message", "")
    details = arguments.get("details", {})

    if not alert_type:
        return Err("alert_type is required")
    if not subject_id:
        return Err("subject_id is required")

    valid_types = [
        "agent_drift",
        "agent_orphan",
        "agent_loop",
        "calibration_poor",
        "prediction_miss",
        "pipeline_stall",
        "engine_fail",
        "sprint_overrun",
        "boundary_breach",
        "metric_gaming",
    ]
    if alert_type not in valid_types:
        return Err(f"invalid alert_type. Valid: {valid_types}")

    valid_severities = ["INFO", "WARNING", "ALERT", "CRITICAL"]
    if severity not in valid_severities:
        return Err(f"invalid severity. Valid: {valid_severities}")

    query = """
        INSERT INTO sentinel.alerts (alert_type, severity, subject_id, message, details)
        VALUES (%s, %s, %s, %s, %s)
        RETURNING alert_id, raised_at
    """

    try:
        conn = get_db_connection()
        with conn.cursor() as cur:
            cur.execute(query, (alert_type, severity, subject_id, message, json.dumps(details)))
            row = cur.fetchone()
        conn.commit()
        conn.close()

        return Ok(
            {
                "success": True,
                "alert_id": row[0],
                "raised_at": row[1].isoformat() if row[1] else None,
                "alert_type": alert_type,
                "severity": severity,
                "subject_id": subject_id,
            }
        )
    except Exception as e:
        return Err(f"Error raising alert: {e}")


async def handle_sentinel_raise_alert(arguments: dict[str, Any]) -> list[TextContent]:
    """Raise a sentinel alert."""
    result = _raise_alert_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2))]
    return [TextContent(type="text", text=f"Error: {result.error}")]


def _get_alerts_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for getting sentinel alerts, returning a Result."""
    alert_type = arguments.get("alert_type")
    severity = arguments.get("severity")
    unresolved_only = arguments.get("unresolved_only", True)
    hours_back = arguments.get("hours_back", 72)
    limit = arguments.get("limit", 50)

    query = """
        SELECT alert_id, raised_at, alert_type, severity, subject_id,
               message, resolved_at, resolved_by
        FROM sentinel.alerts
        WHERE raised_at >= NOW() - INTERVAL '%s hours'
    """
    params = [hours_back]

    if unresolved_only:
        query += " AND resolved_at IS NULL"
    if alert_type:
        query += " AND alert_type = %s"
        params.append(alert_type)
    if severity:
        query += " AND severity = %s"
        params.append(severity)

    query += " ORDER BY raised_at DESC LIMIT %s"
    params.append(limit)

    try:
        conn = get_db_connection()
        with conn.cursor() as cur:
            cur.execute(query, params)
            rows = cur.fetchall()
        conn.close()

        alerts = []
        for row in rows:
            alerts.append(
                {
                    "alert_id": row[0],
                    "raised_at": row[1].isoformat() if row[1] else None,
                    "alert_type": row[2],
                    "severity": row[3],
                    "subject_id": row[4],
                    "message": row[5],
                    "resolved_at": row[6].isoformat() if row[6] else None,
                    "resolved_by": row[7],
                }
            )

        return Ok({"count": len(alerts), "unresolved_only": unresolved_only, "alerts": alerts})
    except Exception as e:
        return Err(f"Error querying alerts: {e}")


async def handle_sentinel_get_alerts(arguments: dict[str, Any]) -> list[TextContent]:
    """Query alerts with optional filters."""
    result = _get_alerts_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2, default=str))]
    return [TextContent(type="text", text=result.error)]


def _resolve_alert_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for resolving a sentinel alert, returning a Result."""
    alert_id = arguments.get("alert_id")
    resolved_by = arguments.get("resolved_by", "system")
    resolution_notes = arguments.get("resolution_notes", "")

    if not alert_id:
        return Err("alert_id is required")

    query = """
        UPDATE sentinel.alerts
        SET resolved_at = NOW(), resolved_by = %s, resolution_notes = %s
        WHERE alert_id = %s AND resolved_at IS NULL
        RETURNING alert_id, resolved_at
    """

    try:
        conn = get_db_connection()
        with conn.cursor() as cur:
            cur.execute(query, (resolved_by, resolution_notes, alert_id))
            row = cur.fetchone()
        conn.commit()
        conn.close()

        if row:
            return Ok(
                {
                    "success": True,
                    "alert_id": row[0],
                    "resolved_at": row[1].isoformat() if row[1] else None,
                    "resolved_by": resolved_by,
                }
            )
        else:
            return Err(f"Alert {alert_id} not found or already resolved")
    except Exception as e:
        return Err(f"Error resolving alert: {e}")


async def handle_sentinel_resolve_alert(arguments: dict[str, Any]) -> list[TextContent]:
    """Resolve an alert."""
    result = _resolve_alert_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2))]
    return [TextContent(type="text", text=result.error)]


def _log_observation_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for logging a sentinel observation, returning a Result."""
    observation_type = arguments.get("observation_type")
    subject_type = arguments.get("subject_type")
    subject_id = arguments.get("subject_id")
    severity = arguments.get("severity", "INFO")
    details = arguments.get("details", {})

    if not observation_type:
        return Err("observation_type is required")
    if not subject_type:
        return Err("subject_type is required")
    if not subject_id:
        return Err("subject_id is required")

    valid_types = ["spawn", "despawn", "invoke", "complete", "error", "retry"]
    if observation_type not in valid_types:
        return Err(f"invalid observation_type. Valid: {valid_types}")

    query = """
        INSERT INTO sentinel.observations (observation_type, subject_type, subject_id, severity, details)
        VALUES (%s, %s, %s, %s, %s)
        RETURNING observation_id, observed_at
    """

    try:
        conn = get_db_connection()
        with conn.cursor() as cur:
            cur.execute(query, (observation_type, subject_type, subject_id, severity, json.dumps(details)))
            row = cur.fetchone()
        conn.commit()
        conn.close()

        return Ok({"success": True, "observation_id": row[0], "observed_at": row[1].isoformat() if row[1] else None})
    except Exception as e:
        return Err(f"Error logging observation: {e}")


async def handle_sentinel_log_observation(arguments: dict[str, Any]) -> list[TextContent]:
    """Log an observation to sentinel."""
    result = _log_observation_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2))]
    return [TextContent(type="text", text=f"Error: {result.error}")]


def _get_calibration_stats_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for getting calibration stats, returning a Result."""
    agent_name = arguments.get("agent_name")
    sprint_id = arguments.get("sprint_id")
    limit = arguments.get("limit", 20)

    if not agent_name:
        return Err("agent_name is required")

    # Query BLOB-2 records with Brier scores
    query = """
        SELECT blob_id, created_at, task_code, sprint_id, brier_score, data
        FROM sentinel.blobs
        WHERE blob_type = 'BLOB-2' AND agent_name = %s AND brier_score IS NOT NULL
    """
    params = [agent_name]

    if sprint_id:
        query += " AND sprint_id = %s"
        params.append(sprint_id)

    query += " ORDER BY created_at DESC LIMIT %s"
    params.append(limit)

    try:
        conn = get_db_connection()
        with conn.cursor() as cur:
            cur.execute(query, params)
            rows = cur.fetchall()
        conn.close()

        if not rows:
            return Ok({"agent_name": agent_name, "count": 0, "message": "No BLOB-2 records found for this agent"})

        # Calculate stats
        brier_scores = [float(row[4]) for row in rows if row[4] is not None]
        avg_brier = sum(brier_scores) / len(brier_scores) if brier_scores else None
        min_brier = min(brier_scores) if brier_scores else None
        max_brier = max(brier_scores) if brier_scores else None

        # Rating
        if avg_brier is None:
            rating = "unknown"
        elif avg_brier <= 0.10:
            rating = "excellent"
        elif avg_brier <= 0.25:
            rating = "good"
        elif avg_brier <= 0.40:
            rating = "needs_improvement"
        else:
            rating = "poor"

        records = []
        for row in rows:
            records.append(
                {
                    "blob_id": str(row[0]),
                    "created_at": row[1].isoformat() if row[1] else None,
                    "task_code": row[2],
                    "sprint_id": row[3],
                    "brier_score": float(row[4]) if row[4] else None,
                }
            )

        return Ok(
            {
                "agent_name": agent_name,
                "count": len(brier_scores),
                "statistics": {
                    "average_brier": round(avg_brier, 4) if avg_brier else None,
                    "min_brier": round(min_brier, 4) if min_brier else None,
                    "max_brier": round(max_brier, 4) if max_brier else None,
                    "rating": rating,
                },
                "recent_records": records[:10],
            }
        )
    except Exception as e:
        return Err(f"Error getting calibration stats: {e}")


async def handle_sentinel_get_calibration_stats(arguments: dict[str, Any]) -> list[TextContent]:
    """Get calibration statistics for an agent from sentinel.blobs."""
    result = _get_calibration_stats_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=json.dumps(result.value, indent=2, default=str))]
    return [TextContent(type="text", text=f"Error: {result.error}")]
