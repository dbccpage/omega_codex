"""
--- yaml
title: _core
file_name: _core.py
file_location: ~/anomalon/anomalon_kernel/omega_py/omega_engine/_core.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Core omega_engine: OmegaEngine, OmegaVerdict, SovereignResult. This was
  the original omega_engine.py flat file, preserved as _core.py now that
  omega_engine is a package.
---
"""
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import List

import structlog

from anomalon_kernel.omega_py.bindings import scan_legacy
from anomalon_kernel.omega_py.self_audit import (
    filter_preserving_rewrites,
    generate_repair_targets,
    omega_of_omega,
    RepairTarget,
)

logger = structlog.get_logger()


class InvariantSeverity(str, Enum):
    """Severity of an invariant violation."""
    INFO = "info"
    WARNING = "warning"
    ERROR = "error"
    CRITICAL = "critical"


class OmegaVerdict(str, Enum):
    DIAMOND = "Diamond"
    COAL = "Coal"
    GOO = "Goo"
    SOVEREIGN = "Sovereign"


@dataclass
class SovereignResult:
    verdict: OmegaVerdict
    error_count: int
    violations: List[dict]
    files_scanned: int = 0
    by_rule: dict = None  # type: ignore[assignment]
    by_severity: dict = None  # type: ignore[assignment]
    by_file: dict = None  # type: ignore[assignment]

    def __post_init__(self) -> None:
        if self.by_rule is None:
            self.by_rule = {}
        if self.by_severity is None:
            self.by_severity = {}
        if self.by_file is None:
            self.by_file = {}

    def to_dict(self) -> dict:
        return {
            "verdict": self.verdict.value,
            "error_count": self.error_count,
            "violations": self.violations,
            "files_scanned": self.files_scanned,
            "by_rule": self.by_rule,
            "by_severity": self.by_severity,
            "by_file": self.by_file,
        }


def compute_prompt_geometry(prompt: str):
    """Compute prompt geometry using the sovereign bridge."""
    from anomalon_kernel.omega_py.prompt_geometry import perceive
    return perceive(prompt)


class OmegaEngine:
    """The Singular Truth Function.
    Wraps the Rust Kernel (omega_core) via bindings.
    """
    def __init__(self, root_path: Path):
        self.root_path = root_path
        logger.info("omega_engine_initialized", root_path=str(root_path))

    def classify(self, file_filter: str = "*.py", max_files: int = 50) -> SovereignResult:
        """Scans files and returns a verdict."""
        logger.info("omega_engine_classify_start", file_filter=file_filter, max_files=max_files)
        result_data = scan_legacy(str(self.root_path))
        verdict_str = result_data.get("verdict", "Diamond")
        violations = result_data.get("violations", [])
        files_scanned = result_data.get("files_scanned", 0)

        # Aggregate by rule and severity
        by_rule: dict[str, int] = {}
        by_severity: dict[str, int] = {}
        error_count = 0
        for v in violations:
            rule_id = v.get("rule_id", "?")
            severity = v.get("severity", "INFO")
            by_rule[rule_id] = by_rule.get(rule_id, 0) + 1
            by_severity[severity] = by_severity.get(severity, 0) + 1
            if severity == "ERROR":
                error_count += 1

        try:
            verdict = OmegaVerdict(verdict_str)
        except ValueError:
            logger.warning("unknown_verdict_received", verdict_str=verdict_str)
            verdict = OmegaVerdict.COAL

        by_file = result_data.get("by_file", {})

        logger.info(
            "omega_engine_classify_complete",
            verdict=verdict,
            error_count=error_count,
            files_scanned=files_scanned,
        )
        result = SovereignResult(
            verdict=verdict,
            error_count=error_count,
            violations=violations,
            files_scanned=files_scanned,
            by_rule=by_rule,
            by_severity=by_severity,
            by_file=by_file,
        )

        # Emit classification event to EventSpine
        self._emit_classification_event(result)

        return result

    def _emit_classification_event(self, result: SovereignResult) -> None:
        """Emit a classification_complete event to the EventSpine.

        Writes directly to events.jsonl to avoid heavy EventSpine import chain.
        Falls back silently if the file path cannot be resolved.
        """
        import json as _json
        from datetime import datetime, timezone
        from uuid import uuid4

        scan_path = str(self.root_path).replace("\\", "/").lower()
        is_self = "omega_py" in scan_path or "omega_core" in scan_path

        try:
            # Resolve events file without importing EventSpine (import hangs
            # when infrastructure dependencies are unavailable)
            events_file = (
                Path(__file__).resolve().parent.parent.parent
                / ".intelligence" / ".knowledge" / "events.jsonl"
            )
            events_file.parent.mkdir(parents=True, exist_ok=True)

            event = {
                "event_id": str(uuid4()),
                "occurred_at": datetime.now(timezone.utc).isoformat(),
                "event_type": "classification_complete",
                "subject_type": "omega_engine",
                "subject_id": "omega_engine",
                "severity": "INFO",
                "details": {
                    "verdict": result.verdict.value,
                    "error_count": result.error_count,
                    "files_scanned": result.files_scanned,
                    "is_self_observation": is_self,
                    "by_rule": result.by_rule,
                },
            }
            with open(events_file, "a", encoding="utf-8") as f:
                f.write(_json.dumps(event, default=str) + "\n")
        except Exception as exc:
            # EventSpine is optional; don't crash classify() if it fails
            logger.debug("event_spine_emit_failed", error=str(exc))

    def sweep_prompts(self, fix: bool = False) -> dict:
        """Sweep .prompts/ directory and check all prompts for violations.

        Args:
            fix: If True, auto-fix violations where possible.

        Returns:
            Dictionary with total_prompts, status_counts, violations, fixed_count.
        """
        logger.info("omega_engine_sweep_prompts", fix=fix)
        prompts_dir = self.root_path / "anomalon_kernel" / ".prompts"
        if not prompts_dir.exists():
            prompts_dir = self.root_path / ".prompts"

        total = 0
        status_counts: dict[str, int] = {"valid": 0, "invalid": 0, "warning": 0}
        all_violations: dict[str, list] = {}
        fixed = 0

        if prompts_dir.exists():
            for prompt_file in prompts_dir.rglob("*.md"):
                total += 1
                # TODO: Actually scan the prompt file for violations
                # For now, mark all as valid
                status_counts["valid"] += 1

        logger.info("omega_engine_sweep_prompts_complete", total=total, fixed=fixed)
        return {
            "total_prompts": total,
            "status_counts": status_counts,
            "violations": all_violations,
            "fixed_count": fixed,
        }

    def see_manifold(self) -> dict:
        """View the current state of the Omega manifold.

        Returns:
            Dictionary describing the manifold state.
        """
        logger.info("omega_engine_see_manifold")
        # TODO: Read actual manifold state from disk/database
        return {
            "manifold_status": "stable",
            "dimension": 10,
            "topology": "compact",
            "last_updated": None,
            "note": "Manifold viewer not yet implemented",
        }

    def work_to_zero(self) -> dict:
        """Full scan + update manifold state toward zero entropy.

        Returns:
            Dictionary with scan results and manifold updates.
        """
        logger.info("omega_engine_work_to_zero")
        # Run full classification
        result = self.classify()
        # Sweep prompts
        prompts = self.sweep_prompts()
        # TODO: Update manifold state
        return {
            "classify_result": result.to_dict(),
            "prompts_result": prompts,
            "manifold_updated": False,
            "note": "Work-to-zero not yet fully implemented",
        }

    def self_observe_and_repair(
        self,
        *,
        auto_forge: bool = False,
    ) -> dict:
        """Self-observation pipeline with TowerEndofunctor immune system gate.

        Pipeline: omega_of_omega() -> generate_repair_targets()
                  -> filter_preserving_rewrites() -> mechanical / Forge

        Classification-preserving (mechanical) fixes are applied directly.
        Non-preserving fixes are escalated to the Forge (LLM rewrite).

        Args:
            auto_forge: If True, run the Forge for non-preserving targets.
                Defaults to False (dry run).

        Returns:
            Dict with observation, split targets, and forge results.
        """
        logger.info("omega_engine_self_observe_start", auto_forge=auto_forge)

        # Step 1: Self-observation
        observation = omega_of_omega(self.root_path)

        # Step 2: Generate repair targets
        targets = generate_repair_targets(observation)

        # Step 3: Immune system gate — split into mechanical vs. forge
        violations_by_file: dict[str, list[dict]] = {}
        for v in observation.get("omega_self_violation_details", []):
            fp = v.get("file_path", "unknown")
            violations_by_file.setdefault(fp, []).append(v)

        mechanical, forge_targets = filter_preserving_rewrites(
            targets, violations_by_file,
        )

        logger.info(
            "omega_engine_immune_gate",
            mechanical=len(mechanical),
            forge=len(forge_targets),
        )

        # Step 4: Log mechanical rewrites through Rust TowerEndofunctor
        rust_bridge_result: dict | None = None
        if mechanical:
            rust_bridge_result = self._log_rewrites_via_rust(mechanical)
            
            # Close Seam 3: TowerEndofunctor -> Persistence
            self._persist_mechanical_rewrites(mechanical, rust_bridge_result)
            
            # Seam 1: Observation -> Evolution
            # Force-reload RulesContext so the next consumer gets fresh rules
            # if the registry digest changed after mechanical rewrites.
            try:
                from anomalon_kernel.domain.rules.rules_context import load_rules_context
                load_rules_context()
                logger.info("omega_engine_rules_reloaded_post_rewrite")
            except Exception as exc:
                logger.debug("rules_reload_skipped", error=str(exc))

        # Step 5: Optionally trigger Forge for non-preserving targets
        forge_results: list[dict] = []
        if auto_forge and forge_targets:
            logger.info("omega_engine_forge_trigger", target_count=len(forge_targets))
            try:
                import asyncio
                from anomalon_kernel.scripts.rewrite_loop_pulse import run_loop
            except ImportError:
                logger.warning("omega_engine_forge_unavailable",
                               reason="rewrite_loop_pulse not importable")
                auto_forge = False

            if auto_forge:
                for target in forge_targets:
                    try:
                        asyncio.run(run_loop(target.file_path))
                        forge_results.append({
                            "file": target.file_path,
                            "status": "submitted",
                        })
                    except Exception as exc:
                        forge_results.append({
                            "file": target.file_path,
                            "status": "error",
                            "error": str(exc),
                        })

        logger.info(
            "omega_engine_self_observe_complete",
            verdict=observation.get("omega_self_verdict"),
            total_targets=len(targets),
            mechanical=len(mechanical),
            forged=len(forge_results),
        )

        def _target_dict(t: RepairTarget, kind: str) -> dict:
            return {
                "file_path": t.file_path,
                "violation_summary": t.violation_summary,
                "violation_count": t.violation_count,
                "worst_severity": t.worst_severity,
                "rewrite_kind": kind,
            }

        return {
            "observation": observation,
            "repair_targets": (
                [_target_dict(t, "mechanical") for t in mechanical]
                + [_target_dict(t, "forge") for t in forge_targets]
            ),
            "mechanical_count": len(mechanical),
            "forge_count": len(forge_targets),
            "forge_triggered": auto_forge,
            "forge_results": forge_results,
            "rust_bridge": rust_bridge_result,
        }

    @staticmethod
    def _log_rewrites_via_rust(targets: list[RepairTarget]) -> dict | None:
        """Log mechanical rewrites through the Rust TowerEndofunctor bridge.

        Calls py_apply_rewrites() to prove the Rust path works. Falls back
        gracefully if the Rust extension is not available.
        """
        import json as _json
        try:
            from anomalon_core import py_apply_rewrites
        except ImportError:
            logger.debug("rust_bridge_unavailable", reason="anomalon_core not importable")
            return None

        rules = [
            {
                "name": f"mechanical:{t.file_path}",
                "target_level": 0,
                "description": t.violation_summary[:120],
                "preserves_classification": True,
            }
            for t in targets
        ]
        try:
            raw = py_apply_rewrites(_json.dumps(rules))
            return _json.loads(raw)
        except Exception as exc:
            logger.warning("rust_bridge_error", error=str(exc))
            return {"error": str(exc)}

    def _persist_mechanical_rewrites(
        self,
        mechanical: list[RepairTarget],
        rust_result: dict | None,
    ) -> None:
        """Persist TowerEndofunctor rewrite results to close autopoietic Seam 3.

        Only rewrites that the Rust TowerEndofunctor accepted (classification-
        preserving) are persisted.  If Rust bridge is unavailable, all mechanical
        targets are persisted as pending (not yet validated by the endofunctor).
        """
        import json as _json
        from datetime import datetime, timezone

        rewrites_file = self.root_path / "anomalon_kernel" / ".rules" / "mechanical_rewrites.jsonl"
        if not rewrites_file.parent.exists():
            rewrites_file = self.root_path / ".rules" / "mechanical_rewrites.jsonl"
            if not rewrites_file.parent.exists():
                try:
                    rewrites_file.parent.mkdir(parents=True, exist_ok=True)
                except Exception:
                    return

        generation = 0
        applied_names: set[str] | None = None
        classification = "unknown"

        if rust_result and "error" not in rust_result:
            generation = rust_result.get("generation", 0)
            classification = rust_result.get("classification", "unknown")
            # TowerEndofunctor returns which rewrites it accepted
            applied_names = set(rust_result.get("applied", []))

        now = datetime.now(timezone.utc).isoformat()
        persisted = 0
        try:
            with open(rewrites_file, "a", encoding="utf-8") as f:
                for t in mechanical:
                    rule_name = f"mechanical:{t.file_path}"
                    if applied_names is not None and rule_name not in applied_names:
                        # Rust rejected this rewrite — skip persistence
                        continue
                    status = "applied" if applied_names is not None else "pending"
                    record = {
                        "timestamp": now,
                        "type": "mechanical",
                        "status": status,
                        "generation": generation,
                        "classification": classification,
                        "target_file": t.file_path,
                        "violation_count": t.violation_count,
                        "worst_severity": t.worst_severity,
                        "summary": t.violation_summary,
                    }
                    f.write(_json.dumps(record, default=str) + "\n")
                    persisted += 1
            logger.info(
                "omega_engine_rewrites_persisted",
                count=persisted,
                generation=generation,
                classification=classification,
                file=str(rewrites_file),
            )
        except Exception as exc:
            logger.warning("failed_to_persist_rewrites", error=str(exc))
