"""
--- yaml
title: evaluation_handlers_fs
file_name: evaluation_handlers_fs.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
File-based BLOB evaluation handler.

Replaces database writes to agents.evaluations_sprints with file-based storage:
- BLOB templates: .anomalon/blobs/templates/*.json
- BLOB1/BLOB2: anomalon/2_agent_spawn_despawn_blobs/*.json
- Obsidian integration: anomalon/0_memories/ (future)

Sprint 103: Moved from DB to filesystem for simplicity and Obsidian integration.
"""

import json
import logging
import uuid
from datetime import datetime, timezone
from pathlib import Path

from anomalon_kernel.domain import Err, Ok, Result

logger = logging.getLogger(__name__)

# Base paths
PROJECT_ROOT = Path(__file__).parent.parent.parent.parent
BLOB_TEMPLATES_DIR = PROJECT_ROOT / "sdlc" / "blobs" / "templates"
BLOB_OUTPUT_DIR = PROJECT_ROOT / "anomalon" / "2_agent_spawn_despawn_blobs"
EXECUTION_LOG_DIR = PROJECT_ROOT / "anomalon" / "1_execution_logs"
MEMORIES_DIR = PROJECT_ROOT / "anomalon" / "0_memories"


def _ensure_dirs() -> None:
    """Ensure all required directories exist."""
    BLOB_TEMPLATES_DIR.mkdir(parents=True, exist_ok=True)
    BLOB_OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    EXECUTION_LOG_DIR.mkdir(parents=True, exist_ok=True)
    MEMORIES_DIR.mkdir(parents=True, exist_ok=True)


def get_blob_template(template_name: str) -> dict | None:
    """Load a BLOB template from filesystem.

    Args:
        template_name: Name of the template (without .json extension)

    Returns:
        Template dict or None if not found
    """
    template_path = BLOB_TEMPLATES_DIR / f"{template_name}.json"
    if template_path.exists():
        with open(template_path, "r") as f:
            return json.load(f)
    return None


def list_blob_templates() -> list[str]:
    """List all available BLOB templates."""
    _ensure_dirs()
    return [p.stem for p in BLOB_TEMPLATES_DIR.glob("*.json")]


def _generate_blob_filename(blob_type: str, agent_name: str) -> str:
    """Generate a unique filename for a BLOB."""
    timestamp = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H%M%S")
    return f"{timestamp}_{agent_name}_{blob_type}.json"


def _compute_brier_score(p: float, actual: int) -> float:
    """Compute Brier score for a single prediction."""
    return (p - actual) ** 2


def submit_evaluation_start_fs(payload: dict) -> Result[dict, str]:
    """Handle START evaluation submission (file-based).

    Writes BLOB1 to filesystem instead of database.

    Args:
        payload: START payload with required fields:
            - agent_code: str
            - task_code: str
            - sprint_id: int (optional)
            - predictions: dict
            - template_name: str (optional, defaults to "standard_task")

    Returns:
        Ok with dict containing evaluation_id on success, Err with error message on failure.
    """
    _ensure_dirs()

    try:
        agent_code = payload.get("agent_code", "unknown")
        task_code = payload.get("task_code", "unknown")
        sprint_id = payload.get("sprint_id")
        predictions = payload.get("predictions", {})
        template_name = payload.get("template_name", "standard_task")
        context = payload.get("context", {})

        # Generate unique ID
        evaluation_id = str(uuid.uuid4())
        start_client_request_id = payload.get("start_client_request_id", evaluation_id)

        # Load template if specified
        template = get_blob_template(template_name)
        targets = template.get("targets", {}) if template else {}

        # Create BLOB1
        timestamp = datetime.now(timezone.utc).isoformat()
        blob1 = {
            "blob_type": "BLOB-1",
            "evaluation_id": evaluation_id,
            "start_client_request_id": start_client_request_id,
            "timestamp": timestamp,
            "agent_code": agent_code,
            "task_code": task_code,
            "sprint_id": sprint_id,
            "template_name": template_name,
            "targets": targets,
            "predictions": predictions,
            "context": context,
            "schema_version": "6.2-fs",  # Filesystem variant
        }

        # Write to filesystem
        filename = _generate_blob_filename("BLOB1", agent_code)
        blob_path = BLOB_OUTPUT_DIR / filename
        with open(blob_path, "w") as f:
            json.dump(blob1, f, indent=2)

        # Log to execution log
        log_date = datetime.now().strftime("%Y-%m-%d")
        log_path = EXECUTION_LOG_DIR / f"{log_date}_execution.md"
        log_entry = f"{timestamp} | BLOB1 | {agent_code} | task={task_code} | eval_id={evaluation_id}\n"

        with open(log_path, "a") as f:
            f.write(log_entry)

        logger.info(f"BLOB1 written: {blob_path}")

        return Ok({
            "success": True,
            "evaluation_id": evaluation_id,
            "start_client_request_id": start_client_request_id,
            "blob_path": str(blob_path),
            "agent_code": agent_code,
            "task_code": task_code,
            "message": f"BLOB1 written to {blob_path}",
        })

    except Exception as e:
        logger.error(f"Failed to write BLOB1: {e}")
        return Err(f"Failed to write BLOB1: {e}")


def submit_evaluation_end_fs(payload: dict) -> Result[dict, str]:
    """Handle END evaluation submission (file-based).

    Writes BLOB2 to filesystem instead of database.
    Computes Brier scores by finding matching BLOB1.

    Args:
        payload: END payload with required fields:
            - evaluation_id or start_client_request_id: str
            - actuals: dict
            - outcome: dict (optional)

    Returns:
        Ok with dict containing evaluation_id and brier_score, Err on failure.
    """
    _ensure_dirs()

    try:
        evaluation_id = payload.get("evaluation_id")
        start_client_request_id = payload.get("start_client_request_id", evaluation_id)
        actuals = payload.get("actuals", {})
        outcome = payload.get("outcome", {})

        # Find matching BLOB1
        blob1 = None
        blob1_path = None
        for blob_file in BLOB_OUTPUT_DIR.glob("*_BLOB1.json"):
            with open(blob_file, "r") as f:
                candidate = json.load(f)
                if (
                    candidate.get("evaluation_id") == evaluation_id
                    or candidate.get("start_client_request_id") == start_client_request_id
                ):
                    blob1 = candidate
                    blob1_path = blob_file
                    break

        if not blob1:
            return Err(f"No matching BLOB1 found for evaluation_id={evaluation_id}")

        agent_code = blob1.get("agent_code", "unknown")
        task_code = blob1.get("task_code", "unknown")
        predictions = blob1.get("predictions", {})

        # Compute Brier scores
        brier_scores = {}
        total_brier = 0.0
        count = 0

        # Success prediction
        if "success_v1" in predictions:
            p = predictions["success_v1"].get("p", 0.5)
            actual = 1 if actuals.get("success", actuals.get("actual", False)) else 0
            brier = _compute_brier_score(p, actual)
            brier_scores["success_v1"] = brier
            total_brier += brier
            count += 1
        elif "p_success" in predictions:
            p = predictions["p_success"]
            actual = 1 if actuals.get("success", actuals.get("actual", False)) else 0
            brier = _compute_brier_score(p, actual)
            brier_scores["success_v1"] = brier
            total_brier += brier
            count += 1

        aggregate_brier = total_brier / count if count > 0 else None

        # Create BLOB2
        timestamp = datetime.now(timezone.utc).isoformat()
        blob2 = {
            "blob_type": "BLOB-2",
            "evaluation_id": evaluation_id,
            "start_client_request_id": start_client_request_id,
            "timestamp": timestamp,
            "agent_code": agent_code,
            "task_code": task_code,
            "sprint_id": blob1.get("sprint_id"),
            "predictions": predictions,  # From BLOB1 for reference
            "actuals": actuals,
            "outcome": outcome,
            "brier_scores": brier_scores,
            "brier_score_aggregate": aggregate_brier,
            "started_at": blob1.get("timestamp"),
            "completed_at": timestamp,
            "schema_version": "6.2-fs",
        }

        # Write to filesystem
        filename = _generate_blob_filename("BLOB2", agent_code)
        blob_path = BLOB_OUTPUT_DIR / filename
        with open(blob_path, "w") as f:
            json.dump(blob2, f, indent=2)

        # Log to execution log
        log_date = datetime.now().strftime("%Y-%m-%d")
        log_path = EXECUTION_LOG_DIR / f"{log_date}_execution.md"
        log_entry = f"{timestamp} | BLOB2 | {agent_code} | task={task_code} | brier={aggregate_brier:.4f if aggregate_brier else 'N/A'}\n"

        with open(log_path, "a") as f:
            f.write(log_entry)

        logger.info(f"BLOB2 written: {blob_path} (Brier: {aggregate_brier})")

        return Ok({
            "success": True,
            "evaluation_id": evaluation_id,
            "blob_path": str(blob_path),
            "blob1_path": str(blob1_path),
            "brier_score": aggregate_brier,
            "brier_scores": brier_scores,
            "agent_code": agent_code,
            "task_code": task_code,
            "message": f"BLOB2 written to {blob_path}",
        })

    except Exception as e:
        logger.error(f"Failed to write BLOB2: {e}")
        return Err(f"Failed to write BLOB2: {e}")


def find_orphan_blobs() -> Result[list[dict], str]:
    """Find BLOB1s without matching BLOB2s (orphaned spawns).

    Returns:
        Ok with list of orphaned BLOB1 records, Err on failure.
    """
    _ensure_dirs()

    try:
        # Get all evaluation_ids from BLOB2s
        completed_ids = set()
        for blob_file in BLOB_OUTPUT_DIR.glob("*_BLOB2.json"):
            with open(blob_file, "r") as f:
                blob2 = json.load(f)
                completed_ids.add(blob2.get("evaluation_id"))
                completed_ids.add(blob2.get("start_client_request_id"))

        # Find BLOB1s without matching BLOB2
        orphans = []
        for blob_file in BLOB_OUTPUT_DIR.glob("*_BLOB1.json"):
            with open(blob_file, "r") as f:
                blob1 = json.load(f)
                eval_id = blob1.get("evaluation_id")
                start_id = blob1.get("start_client_request_id")
                if eval_id not in completed_ids and start_id not in completed_ids:
                    orphans.append(
                        {
                            "path": str(blob_file),
                            "blob": blob1,
                        }
                    )

        return Ok(orphans)
    except Exception as e:
        return Err(f"Failed to scan for orphan BLOBs: {e}")


def get_agent_calibration_summary(agent_code: str) -> Result[dict, str]:
    """Get calibration summary for an agent.

    Returns:
        Ok with summary dict containing average Brier score and task breakdown,
        Err on failure.
    """
    _ensure_dirs()

    try:
        brier_scores = []
        tasks: dict[str, list[float]] = {}

        for blob_file in BLOB_OUTPUT_DIR.glob("*_BLOB2.json"):
            with open(blob_file, "r") as f:
                blob2 = json.load(f)
                if blob2.get("agent_code") == agent_code:
                    brier = blob2.get("brier_score_aggregate")
                    task = blob2.get("task_code")
                    if brier is not None:
                        brier_scores.append(brier)
                        if task not in tasks:
                            tasks[task] = []
                        tasks[task].append(brier)

        avg_brier = sum(brier_scores) / len(brier_scores) if brier_scores else None

        return Ok({
            "agent_code": agent_code,
            "total_evaluations": len(brier_scores),
            "average_brier_score": avg_brier,
            "calibration_grade": _brier_to_grade(avg_brier) if avg_brier else "N/A",
            "tasks": {k: sum(v) / len(v) for k, v in tasks.items()},
        })
    except Exception as e:
        return Err(f"Failed to compute calibration summary: {e}")


def _brier_to_grade(brier: float) -> str:
    """Convert Brier score to letter grade."""
    if brier < 0.1:
        return "A"
    elif brier < 0.2:
        return "B"
    elif brier < 0.3:
        return "C"
    elif brier < 0.4:
        return "D"
    else:
        return "F"
