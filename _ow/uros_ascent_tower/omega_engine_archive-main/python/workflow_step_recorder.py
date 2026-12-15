"""
--- yaml
title: workflow_step_recorder
file_name: workflow_step_recorder.py
file_location: ~/anomalon/anomalon_kernel/application/services/workflow_step_recorder.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Record Diamond Press (and other) phase steps to orchestration.workflows.workflow_steps.

Sprint 137 – Database Pulse: every agent phase visible in the DB (the "Mind" of the machine).
"""

from __future__ import annotations

import logging
from typing import Any

from sqlalchemy import text
from sqlalchemy.engine import create_engine

from anomalon_kernel.infrastructure.settings import get_settings

logger = logging.getLogger(__name__)


def record_workflow_step(
    correlation_id: str,
    phase: str,
    agent: str,
    iteration: int,
    summary: str = "",
    output_payload: dict[str, Any] | None = None,
    model_used: str = "",
    run_label: str | None = None,
) -> None:
    """INSERT one row into workflows.workflow_steps. Safe to call from sync context.

    Does not raise; logs and returns on connection/insert errors so the pipeline
    can continue even when the orchestration DB is unavailable.
    """
    try:
        url = get_settings().orchestration_database_url
        engine = create_engine(url)
        with engine.connect() as conn:
            conn.execute(
                text("""
                    INSERT INTO workflows.workflow_steps
                    (correlation_id, run_label, phase, agent, iteration, summary, output_payload, model_used)
                    VALUES (:correlation_id, :run_label, :phase, :agent, :iteration, :summary,
                            CAST(:output_payload AS jsonb), :model_used)
                """),
                {
                    "correlation_id": correlation_id,
                    "run_label": run_label,
                    "phase": phase,
                    "agent": agent,
                    "iteration": iteration,
                    "summary": (summary or "")[:2000],
                    "output_payload": __import__("json").dumps(output_payload or {}),
                    "model_used": model_used or "",
                },
            )
            conn.commit()
    except Exception as e:
        logger.warning("Failed to record workflow step to orchestration DB: %s", e)
