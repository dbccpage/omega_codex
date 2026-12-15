"""
--- yaml
title: metrics_collector
file_name: metrics_collector.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/metrics_collector.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Metrics Collector - Persistence layer for sprint construction metrics

Handles saving metrics to:
- PostgreSQL database (sdlc schema)
- JSON files in sprint directory
- Markdown summary files

Metrics tracked:
- Agent performance (duration, tokens, items processed)
- Quality scores (completeness, clarity, consistency)
- Epistemic metrics (predictions, confidence, uncertainty)
- Frankfurt alignment (sincerity, truth-tracking, bullshit indicators)
"""

from __future__ import annotations

import json
from datetime import datetime
from pathlib import Path
from typing import Any, Optional

from sqlalchemy.orm import Session

from backend.logging_config import get_logger
from anomalon_kernel.application.services.sdlc.agent_invoker import AgentMetrics
from anomalon_kernel.application.services.sdlc.construction import SprintConstructionOrchestrator

log = get_logger(__name__)


class MetricsCollector:
    """
    Collects and persists metrics from sprint construction.

    Usage:
        collector = MetricsCollector(
            orchestrator=orchestrator,
            db=db_session,  # optional
        )

        # Record agent metrics
        collector.record_agent_metrics(agent_metrics)

        # Generate final report
        collector.generate_final_report()
    """

    def __init__(
        self,
        orchestrator: SprintConstructionOrchestrator,
        db: Optional[Session] = None,
    ):
        self.orchestrator = orchestrator
        self.db = db
        self.metrics_file = orchestrator.output_dir / "metrics.json"
        self._agent_metrics: list[dict[str, Any]] = []

    def record_agent_metrics(self, metrics: AgentMetrics) -> None:
        """Record metrics from an agent's work."""
        metrics_dict = metrics.to_dict()
        self._agent_metrics.append(metrics_dict)

        # Append to file
        self._save_metrics_to_file()

        # Save to database if available
        if self.db:
            self._save_metrics_to_db(metrics_dict)

        log.info(
            "Agent metrics recorded",
            agent_code=metrics.agent_code,
            phase=metrics.phase,
        )

    def _save_metrics_to_file(self) -> None:
        """Save all collected metrics to JSON file."""
        self.metrics_file.parent.mkdir(parents=True, exist_ok=True)

        full_metrics = {
            "sprint_code": self.orchestrator.sprint_code,
            "collected_at": datetime.utcnow().isoformat(),
            "agent_metrics": self._agent_metrics,
            "construction_summary": self.orchestrator.get_progress_summary(),
        }

        with open(self.metrics_file, "w") as f:
            json.dump(full_metrics, f, indent=2)

    def _save_metrics_to_db(self, metrics: dict[str, Any]) -> None:
        """Save metrics to database."""
        if not self.db:
            return

        try:
            # Import here to avoid circular deps
            from backend.sprints.models import AgentActivity

            # Create activity record
            activity = AgentActivity(
                agent_code=metrics["agent_code"],
                task_code=f"CONSTRUCT-{self.orchestrator.sprint_code}",
                status="complete",
                started_at=datetime.fromisoformat(metrics["started_at"]),
                completed_at=(datetime.fromisoformat(metrics["completed_at"]) if metrics.get("completed_at") else None),
                duration_seconds=metrics.get("duration_seconds"),
                metrics=metrics.get("performance", {}),
                self_evaluation=metrics.get("quality", {}),
                self_score=(
                    metrics.get("quality", {}).get("completeness_score", 0.0)
                    + metrics.get("quality", {}).get("clarity_score", 0.0)
                    + metrics.get("quality", {}).get("consistency_score", 0.0)
                )
                / 3.0,
            )

            self.db.add(activity)
            self.db.commit()

            log.debug("Metrics saved to database", activity_id=activity.activity_id)

        except Exception as e:
            log.error(f"Failed to save metrics to database: {e}")
            self.db.rollback()

    def generate_markdown_report(self) -> str:
        """Generate a markdown summary report."""
        state = self.orchestrator.state
        if not state:
            return "# No construction data available"

        report = []
        report.append(f"# Sprint {self.orchestrator.sprint_code} Construction Metrics")
        report.append("")
        report.append(f"**Generated:** {datetime.utcnow().isoformat()}")
        report.append(f"**Status:** {state.status}")
        report.append("")

        # Summary section
        summary = self.orchestrator.get_progress_summary()
        report.append("## Summary")
        report.append("")
        report.append(f"- **Phases Completed:** {summary['phases_completed']}/{summary['phases_total']}")
        report.append(f"- **Progress:** {summary['progress_percent']}%")
        report.append(f"- **Started:** {summary['started_at']}")
        report.append(f"- **Issues:** {summary['issues_count']}")
        report.append("")

        # Agent performance table
        report.append("## Agent Performance")
        report.append("")
        report.append("| Agent | Phase | Duration | Items | Completeness |")
        report.append("|-------|-------|----------|-------|--------------|")

        for metrics in self._agent_metrics:
            agent = metrics.get("agent_code", "N/A")
            phase = metrics.get("phase", "N/A")
            duration = f"{metrics.get('duration_seconds', 0):.0f}s"
            items = metrics.get("performance", {}).get("items_processed", 0)
            completeness = metrics.get("quality", {}).get("completeness_score", 0)
            report.append(f"| {agent} | {phase} | {duration} | {items} | {completeness:.2f} |")

        report.append("")

        # Frankfurt alignment section
        report.append("## Frankfurt Alignment")
        report.append("")
        report.append("| Agent | Sincerity | Truth-Tracking | Bullshit Score |")
        report.append("|-------|-----------|----------------|----------------|")

        for metrics in self._agent_metrics:
            agent = metrics.get("agent_code", "N/A")
            frankfurt = metrics.get("frankfurt_alignment", {})
            sincerity = frankfurt.get("sincerity_score", 0)
            truth = frankfurt.get("truth_tracking_score", 0)
            # Bullshit score is inverse of quality
            bs_score = 1.0 - (sincerity + truth) / 2.0
            report.append(f"| {agent} | {sincerity:.2f} | {truth:.2f} | {bs_score:.2f} |")

        report.append("")

        # Issues section
        if state.issues:
            report.append("## Issues Encountered")
            report.append("")
            for issue in state.issues:
                report.append(f"- {issue}")
            report.append("")

        # Phase details
        report.append("## Phase Details")
        report.append("")

        for phase_value, result in state.phase_results.items():
            report.append(f"### {phase_value.replace('_', ' ').title()}")
            report.append("")
            report.append(f"- **Agent:** {result.agent_code}")
            report.append(f"- **Status:** {result.status.value}")
            report.append(f"- **Duration:** {result.duration_seconds:.0f}s")
            report.append(f"- **Output:** {result.output_file}")

            if result.handoff_notes:
                report.append(f"- **Handoff Notes:** {result.handoff_notes}")

            if result.issues:
                report.append(f"- **Issues:** {', '.join(result.issues)}")

            report.append("")

        return "\n".join(report)

    def generate_final_report(self) -> Path:
        """Generate and save the final metrics report."""
        # Save JSON metrics
        self._save_metrics_to_file()

        # Generate and save markdown report
        md_report = self.generate_markdown_report()
        md_file = self.orchestrator.output_dir / "metrics_report.md"

        with open(md_file, "w") as f:
            f.write(md_report)

        log.info(
            "Final metrics report generated",
            json_file=str(self.metrics_file),
            md_file=str(md_file),
        )

        return md_file

    def get_aggregate_stats(self) -> dict[str, Any]:
        """Calculate aggregate statistics across all phases."""
        if not self._agent_metrics:
            return {}

        total_duration = sum(m.get("duration_seconds", 0) for m in self._agent_metrics)
        total_items = sum(m.get("performance", {}).get("items_processed", 0) for m in self._agent_metrics)
        total_tokens = sum(m.get("performance", {}).get("tokens_used", 0) for m in self._agent_metrics)

        # Quality averages
        completeness_scores = [
            m.get("quality", {}).get("completeness_score", 0)
            for m in self._agent_metrics
            if m.get("quality", {}).get("completeness_score")
        ]
        avg_completeness = sum(completeness_scores) / len(completeness_scores) if completeness_scores else 0

        # Frankfurt averages
        sincerity_scores = [
            m.get("frankfurt_alignment", {}).get("sincerity_score", 0)
            for m in self._agent_metrics
            if m.get("frankfurt_alignment", {}).get("sincerity_score")
        ]
        avg_sincerity = sum(sincerity_scores) / len(sincerity_scores) if sincerity_scores else 0

        return {
            "total_phases": len(self._agent_metrics),
            "total_duration_seconds": total_duration,
            "total_duration_minutes": round(total_duration / 60, 2),
            "total_items_processed": total_items,
            "total_tokens_used": total_tokens,
            "avg_completeness_score": round(avg_completeness, 3),
            "avg_sincerity_score": round(avg_sincerity, 3),
            "avg_phase_duration_seconds": (
                round(total_duration / len(self._agent_metrics), 1) if self._agent_metrics else 0
            ),
        }


class ConstructionMetricsSchema:
    """
    JSON Schema for construction metrics.

    Used for validation and documentation.
    """

    SCHEMA = {
        "$schema": "http://json-schema.org/draft-07/schema#",
        "title": "SprintConstructionMetrics",
        "type": "object",
        "required": ["sprint_code", "collected_at", "agent_metrics"],
        "properties": {
            "sprint_code": {
                "type": "string",
                "description": "Sprint identifier (e.g., '032')",
            },
            "collected_at": {
                "type": "string",
                "format": "date-time",
                "description": "Timestamp of metrics collection",
            },
            "agent_metrics": {
                "type": "array",
                "items": {
                    "type": "object",
                    "required": ["agent_code", "phase", "started_at"],
                    "properties": {
                        "agent_code": {
                            "type": "string",
                            "description": "Agent identifier",
                        },
                        "phase": {
                            "type": "string",
                            "enum": [
                                "triage",
                                "architecture",
                                "task_breakdown",
                                "estimation",
                                "test_strategy",
                                "review",
                                "approval",
                            ],
                        },
                        "started_at": {"type": "string", "format": "date-time"},
                        "completed_at": {"type": ["string", "null"], "format": "date-time"},
                        "duration_seconds": {"type": "number"},
                        "performance": {
                            "type": "object",
                            "properties": {
                                "items_processed": {"type": "integer"},
                                "tokens_used": {"type": "integer"},
                                "items_per_minute": {"type": "number"},
                            },
                        },
                        "quality": {
                            "type": "object",
                            "properties": {
                                "completeness_score": {"type": "number", "minimum": 0, "maximum": 1},
                                "clarity_score": {"type": "number", "minimum": 0, "maximum": 1},
                                "consistency_score": {"type": "number", "minimum": 0, "maximum": 1},
                            },
                        },
                        "epistemic": {
                            "type": "object",
                            "properties": {
                                "predictions_made": {"type": "integer"},
                                "confidence_avg": {"type": "number"},
                                "uncertainty_acknowledged": {"type": "boolean"},
                                "sources_cited": {"type": "integer"},
                            },
                        },
                        "frankfurt_alignment": {
                            "type": "object",
                            "properties": {
                                "sincerity_score": {"type": "number", "minimum": 0, "maximum": 1},
                                "truth_tracking_score": {"type": "number", "minimum": 0, "maximum": 1},
                                "bullshit_indicators": {"type": "array", "items": {"type": "string"}},
                                "self_assessment_notes": {"type": "string"},
                            },
                        },
                    },
                },
            },
            "construction_summary": {
                "type": "object",
                "properties": {
                    "sprint_code": {"type": "string"},
                    "status": {"type": "string"},
                    "current_phase": {"type": "string"},
                    "phases_completed": {"type": "integer"},
                    "phases_total": {"type": "integer"},
                    "progress_percent": {"type": "integer"},
                    "started_at": {"type": "string"},
                    "issues_count": {"type": "integer"},
                },
            },
        },
    }

    @classmethod
    def get_schema(cls) -> dict[str, Any]:
        """Return the JSON schema."""
        return cls.SCHEMA
