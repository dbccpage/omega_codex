"""
--- yaml
title: sentinel_triggers
file_name: sentinel_triggers.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Sentinel trigger logic for background monitoring.
Detects anomalies and raises alerts.
"""

import json
import logging
from typing import Any, Dict, List

# Adjust import based on where this file is located relative to database.py
# If this is in agents/sentinel_triggers.py, and database is agents/database.py
from .database import get_db_connection

logger = logging.getLogger(__name__)


def check_orphaned_blobs(conn=None) -> List[Dict[str, Any]]:
    """
    Detect BLOB-1 records older than threshold without a corresponding BLOB-2.
    Raises AGENT_ORPHAN alerts for detected orphans.

    Returns:
        List of alerts created.
    """
    should_close = False
    if conn is None:
        conn = get_db_connection()
        should_close = True

    alerts_created = []

    try:
        # Find orphans older than 2 hours
        find_query = """
            SELECT b1.blob_id, b1.agent_name, b1.task_code, b1.created_at
            FROM sentinel.blobs b1
            WHERE b1.blob_type = 'BLOB-1'
              AND b1.created_at < NOW() - INTERVAL '2 hours'
              AND NOT EXISTS (
                SELECT 1 FROM sentinel.blobs b2
                WHERE b2.blob_type = 'BLOB-2' AND b2.blob_1_id = b1.blob_id
              )
              -- Exclude if already alerted recently (optional dedup logic)
              AND NOT EXISTS (
                SELECT 1 FROM sentinel.alerts a
                WHERE a.alert_type = 'agent_orphan'
                  AND a.subject_id = b1.agent_name
                  AND a.details->>'blob_id' = b1.blob_id::text
                  AND a.resolved_at IS NULL
              )
        """

        with conn.cursor() as cur:
            cur.execute(find_query)
            orphans = cur.fetchall()

            for row in orphans:
                blob_id, agent_name, task_code, created_at = row

                # Check if we should insert alert (double check logic handled in query, but good to be safe)
                alert_msg = f"Orphaned BLOB-1 found for {agent_name} (Task: {task_code})"
                alert_details = {
                    "blob_id": str(blob_id),
                    "task_code": task_code,
                    "created_at": created_at.isoformat() if created_at else None,
                }

                insert_query = """
                    INSERT INTO sentinel.alerts (alert_type, severity, subject_id, message, details)
                    VALUES ('agent_orphan', 'WARNING', %s, %s, %s)
                    RETURNING alert_id
                """

                cur.execute(insert_query, (agent_name, alert_msg, json.dumps(alert_details)))
                alert_id = cur.fetchone()[0]
                alerts_created.append({"alert_id": alert_id, "agent_name": agent_name, "blob_id": str(blob_id)})

        conn.commit()

    except Exception as e:
        logger.error(f"Error checking orphaned blobs: {e}")
        conn.rollback()
        raise
    finally:
        if should_close:
            conn.close()

    return alerts_created


def check_calibration_poor(conn=None) -> List[Dict[str, Any]]:
    """
    Detect agents with poor calibration (avg Brier > 0.40) over last 20 tasks.
    Raises CALIBRATION_POOR alerts.
    """
    should_close = False
    if conn is None:
        conn = get_db_connection()
        should_close = True

    alerts_created = []

    try:
        # Find agents with > 5 records and avg brier > 0.40
        find_query = """
            WITH AgentStats AS (
                SELECT agent_name,
                       AVG(brier_score) as avg_brier,
                       COUNT(*) as sample_size
                FROM (
                    SELECT agent_name, brier_score
                    FROM sentinel.blobs
                    WHERE blob_type = 'BLOB-2'
                      AND brier_score IS NOT NULL
                      AND created_at >= NOW() - INTERVAL '7 days'
                    ORDER BY created_at DESC
                    -- Consider implementing LIMIT per agent via lateral join if needed,
                    -- currently taking all in last 7 days
                ) recent
                GROUP BY agent_name
            )
            SELECT agent_name, avg_brier, sample_size
            FROM AgentStats
            -- Trigger at 0.40 (stricter than calibration_store's 0.45) for early warning
            WHERE sample_size >= 5 AND avg_brier > 0.40
            AND NOT EXISTS (
                SELECT 1 FROM sentinel.alerts a
                WHERE a.alert_type = 'calibration_poor'
                  AND a.subject_id = AgentStats.agent_name
                  AND a.resolved_at IS NULL
                  AND a.raised_at >= NOW() - INTERVAL '24 hours' -- No spamming
            )
        """

        with conn.cursor() as cur:
            cur.execute(find_query)
            poor_agents = cur.fetchall()

            for row in poor_agents:
                agent_name, avg_brier, sample_size = row

                alert_msg = f"Poor calibration detected for {agent_name}: Brier {avg_brier:.4f} (n={sample_size})"
                alert_details = {"avg_brier": float(avg_brier), "sample_size": sample_size}

                # CRITICAL at 0.6: approaching random-guess territory (Brier=1.0)
                severity = "CRITICAL" if float(avg_brier) > 0.6 else "WARNING"

                insert_query = """
                    INSERT INTO sentinel.alerts (alert_type, severity, subject_id, message, details)
                    VALUES ('calibration_poor', %s, %s, %s, %s)
                    RETURNING alert_id
                """

                cur.execute(insert_query, (severity, agent_name, alert_msg, json.dumps(alert_details)))
                alert_id = cur.fetchone()[0]
                alerts_created.append({"alert_id": alert_id, "agent_name": agent_name, "avg_brier": float(avg_brier)})

        conn.commit()

    except Exception as e:
        logger.error(f"Error checking calibration: {e}")
        conn.rollback()
        raise
    finally:
        if should_close:
            conn.close()

    return alerts_created


def check_auto_escalation(conn=None) -> List[Dict[str, Any]]:
    """
    Check for alerts triggering blackrod enforcement.
    1. Unresolved 'agent_orphan' checks older than 1 hour.
    2. Unresolved 'calibration_poor' with severity 'CRITICAL'.

    Inserts into sentinel.enforcements and logs action.
    """
    should_close = False
    if conn is None:
        conn = get_db_connection()
        should_close = True

    enforcements = []

    try:
        # Query for enforcement triggers
        query = """
            SELECT alert_id, alert_type, severity, subject_id, raised_at
            FROM sentinel.alerts
            WHERE resolved_at IS NULL
              AND (
                  (alert_type = 'agent_orphan' AND raised_at < NOW() - INTERVAL '1 hour')
                  OR
                  (alert_type = 'calibration_poor' AND severity = 'CRITICAL')
              )
              AND NOT EXISTS (
                  SELECT 1 FROM sentinel.enforcements e
                  WHERE e.alert_id = alerts.alert_id
              )
        """

        with conn.cursor() as cur:
            cur.execute(query)
            triggers = cur.fetchall()

            for row in triggers:
                alert_id, alert_type, severity, subject_id, raised_at = row

                action_type = "SUSPEND_AGENT"
                reason = f"Auto-escalation: {alert_type} ({severity}) persisted since {raised_at}"

                # Insert enforcement
                insert_query = """
                    INSERT INTO sentinel.enforcements
                    (alert_id, enforcement_type, target_type, target_id, authorization_level, result, details)
                    VALUES (%s, %s, 'agent', %s, 'AUTO', 'pending', %s)
                    RETURNING enforcement_id
                """
                details = {"reason": reason, "triggered_by_alert": alert_type}

                cur.execute(insert_query, (alert_id, action_type, subject_id, json.dumps(details)))
                enf_id = cur.fetchone()[0]

                logger.warning(f"BLACKROD ENFORCEMENT TRIGGERED: {action_type} on {subject_id}. ID: {enf_id}")

                enforcements.append({"enforcement_id": enf_id, "target_id": subject_id, "action": action_type})

        if enforcements:
            conn.commit()

    except Exception as e:
        logger.error(f"Error checking auto-escalation: {e}")
        conn.rollback()
    finally:
        if should_close:
            conn.close()

    return enforcements
