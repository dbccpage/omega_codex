"""
--- yaml
title: calibration_store
file_name: calibration_store.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Calibration Filesystem Store.

Sprint 110: L0-004
Writes per-agent calibration snapshots as markdown files to
.anomalon/calibration/{agent_code}.md after each BLOB-2 commit.
"""

import logging
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from .config import REPO_ROOT

logger = logging.getLogger(__name__)

CALIBRATION_DIR = REPO_ROOT / "anomalon_kernel" / ".calibration"


def _rating_from_brier(avg: float) -> str:
    """Map average Brier score to a human-readable rating.

    Aligned with Sprint 110 L0-003 thresholds.
    """
    # Brier score interpretation (lower is better, 0=perfect, 1=worst):
    # <=0.10 Excellent: comparable to domain expert calibration
    # <=0.20 Good: well-calibrated predictions
    # <=0.30 Needs Improvement: systematic over/under-confidence
    # <=0.45 Poor: predictions are unreliable
    # >0.45 Critical: worse than naive base-rate predictor
    if avg <= 0.10:
        return "Excellent"
    elif avg <= 0.20:
        return "Good"
    elif avg <= 0.30:
        return "Needs Improvement"
    elif avg <= 0.45:
        return "Poor"
    else:
        return "Critical"


def _build_snapshot_md(
    agent_code: str,
    task_code: str,
    sprint_id: int | str,
    brier_score: float,
    brier_scores: dict[str, float],
    hindsight_notes: str | None,
    history: list[dict[str, Any]],
) -> str:
    """Build markdown content for a calibration snapshot."""
    # Compute running average from history + current
    all_scores = [h["brier_score"] for h in history if h.get("brier_score") is not None]
    all_scores.append(brier_score)
    avg = sum(all_scores) / len(all_scores) if all_scores else brier_score
    rating = _rating_from_brier(avg)

    now = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")

    lines = [
        f"# Calibration: {agent_code}",
        "",
        f"*Last updated: {now}*",
        "",
        "## Summary",
        "",
        "| Metric | Value |",
        "|--------|-------|",
        f"| Running Average | {avg:.4f} |",
        f"| Rating | {rating} |",
        f"| Latest Score | {brier_score:.4f} |",
        f"| Sample Size | {len(all_scores)} |",
        f"| Latest Task | {task_code} |",
        f"| Sprint | {sprint_id} |",
        "",
    ]

    # Per-target scores
    if brier_scores:
        lines.append("## Per-Target Scores (Latest)")
        lines.append("")
        lines.append("| Target | Score |")
        lines.append("|--------|-------|")
        for target, score in sorted(brier_scores.items()):
            lines.append(f"| {target} | {score:.4f} |")
        lines.append("")

    # Recent history
    if history:
        lines.append("## Recent History")
        lines.append("")
        lines.append("| Date | Task | Brier | Sprint |")
        lines.append("|------|------|-------|--------|")
        for h in history[:10]:  # Last 10
            date = h.get("created_at", "?")
            if isinstance(date, datetime):
                date = date.strftime("%Y-%m-%d")
            lines.append(
                f"| {date} | {h.get('task_code', '?')} | {h.get('brier_score', '?'):.4f} | {h.get('sprint_id', '?')} |"
            )
        lines.append("")

    # Hindsight notes
    if hindsight_notes:
        lines.append("## Hindsight Notes")
        lines.append("")
        lines.append(hindsight_notes)
        lines.append("")

    return "\n".join(lines)


def _fetch_recent_history(agent_code: str, limit: int = 20) -> list[dict[str, Any]]:
    """Fetch recent BLOB-2 history from DB for running average."""
    try:
        from .database import get_db_connection

        conn = get_db_connection()
        try:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    SELECT created_at, task_code, brier_score, sprint_id
                    FROM sentinel.blobs
                    WHERE blob_type = 'BLOB-2'
                      AND agent_name = %s
                      AND brier_score IS NOT NULL
                    ORDER BY created_at DESC
                    LIMIT %s
                    """,
                    (agent_code, limit),
                )
                rows = cur.fetchall()
                return [
                    {
                        "created_at": row[0],
                        "task_code": row[1],
                        "brier_score": float(row[2]),
                        "sprint_id": row[3],
                    }
                    for row in rows
                ]
        finally:
            conn.close()
    except Exception as e:
        logger.warning("Failed to fetch calibration history for %s: %s", agent_code, e)
        return []


def write_calibration_snapshot(
    agent_code: str,
    task_code: str,
    sprint_id: int | str,
    brier_score: float,
    brier_scores: dict[str, float],
    hindsight_notes: str | None = None,
) -> Path:
    """Write/overwrite a calibration snapshot for an agent.

    Args:
        agent_code: Agent identifier.
        task_code: Task that produced this score.
        sprint_id: Sprint number.
        brier_score: Aggregate Brier score.
        brier_scores: Per-target Brier scores.
        hindsight_notes: Optional notes to include.

    Returns:
        Path to the written markdown file.
    """
    CALIBRATION_DIR.mkdir(parents=True, exist_ok=True)
    history = _fetch_recent_history(agent_code)

    md = _build_snapshot_md(
        agent_code=agent_code,
        task_code=task_code,
        sprint_id=sprint_id,
        brier_score=brier_score,
        brier_scores=brier_scores,
        hindsight_notes=hindsight_notes,
        history=history,
    )

    filepath = CALIBRATION_DIR / f"{agent_code}.md"
    filepath.write_text(md, encoding="utf-8")
    logger.info("Calibration snapshot written: %s", filepath)
    return filepath


def add_hindsight_note(agent_code: str, note: str) -> bool:
    """Append a hindsight note to an existing calibration snapshot.

    Returns:
        True if note was appended, False if snapshot doesn't exist.
    """
    filepath = CALIBRATION_DIR / f"{agent_code}.md"
    if not filepath.exists():
        return False

    content = filepath.read_text(encoding="utf-8")

    # Append under Hindsight Notes section
    if "## Hindsight Notes" in content:
        content += f"\n- {note}\n"
    else:
        content += f"\n## Hindsight Notes\n\n- {note}\n"

    filepath.write_text(content, encoding="utf-8")
    return True
