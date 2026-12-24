"""
--- yaml
title: bounty_pipeline_trigger
file_name: bounty_pipeline_trigger.py
file_location: ~/anomalon/anomalon_kernel/scripts/bounty_pipeline_trigger.py
status: Goo
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
thermodynamic_value: >
  Reduces manual invocation entropy by automating bounty classification.
  Energy input: file system events. Energy output: classification events.
  Net entropy reduction: O(n) manual commands → O(1) watcher process.
description: >
  Automated bounty classification pipeline. Watches hardened_lambdas/ for
  file changes, classifies via OmegaChecker, emits events to EventSpine.
  Implementation of Roadmap §1.5.
---

Bounty Pipeline Trigger: Automated file watcher for hardened_lambdas/ directory.

Watches for new/modified .py files in hardened_lambdas/ and triggers the
classification pipeline. Results are emitted to the Event Spine for
downstream consumption.

Implementation of Roadmap §1.5: Bounty Pipeline Trigger.

Usage:
    python -m anomalon_kernel.scripts.bounty_pipeline_trigger
    python -m anomalon_kernel.scripts.bounty_pipeline_trigger --auto-forge
    python -m anomalon_kernel.scripts.bounty_pipeline_trigger --once bounty_030.py
"""
from __future__ import annotations

import argparse
import asyncio
import logging
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import TYPE_CHECKING
from uuid import uuid4

from watchdog.events import FileSystemEvent, FileSystemEventHandler
from watchdog.observers import Observer

# Structured logging
import structlog

if TYPE_CHECKING:
    from anomalon_kernel.application.agents.event_spine import SpineEvent

logger = structlog.get_logger(__name__)

# Path constants
KERNEL_ROOT = Path(__file__).resolve().parent.parent
HARDENED_LAMBDAS_DIR = KERNEL_ROOT / "application" / "engines" / "hardened_lambdas"


def _create_classification_event(
    file_path: str,
    verdict: str,
    violation_count: int,
    coboundary_norm: int | None = None,
    error: str | None = None,
) -> "SpineEvent":
    """Create a SpineEvent for a classification result."""
    from anomalon_kernel.application.agents.event_spine import SpineEvent

    details = {
        "file_path": file_path,
        "verdict": verdict,
        "violation_count": violation_count,
        "source": "bounty_pipeline_trigger",
    }
    if coboundary_norm is not None:
        details["coboundary_norm"] = coboundary_norm
    if error:
        details["error"] = error

    severity = "INFO" if verdict == "Diamond" else "WARNING" if verdict == "Goo" else "ERROR"

    return SpineEvent(
        event_id=str(uuid4()),
        occurred_at=datetime.now(timezone.utc).isoformat(),
        event_type="bounty_classification",
        subject_type="bounty",
        subject_id=Path(file_path).stem,
        severity=severity,
        details=details,
    )


def classify_file(file_path: Path) -> dict:
    """Classify a single Python file using the OmegaChecker.

    Returns a dict with verdict, violations, and optional coboundary data.
    """
    from anomalon_kernel.omega_py.bindings import scan_legacy

    if not file_path.exists() or file_path.suffix != ".py":
        return {"verdict": "Diamond", "violations": [], "files_scanned": 0, "error": "Invalid file"}

    try:
        result = scan_legacy(str(file_path))
        return result
    except Exception as e:
        logger.warning("bounty_classification_error", file=str(file_path), error=str(e))
        return {"verdict": "Coal", "violations": [], "files_scanned": 0, "error": str(e)}


async def run_forge_on_target(file_path: str) -> dict:
    """Run the Forge (Retinue) on a target file for repair.

    This is the full LLM-powered rewrite loop.
    """
    from anomalon_kernel.scripts.rewrite_loop_pulse import run_loop

    try:
        await run_loop(file_path)
        return {"status": "submitted", "file": file_path}
    except Exception as e:
        logger.error("forge_invocation_failed", file=file_path, error=str(e))
        return {"status": "error", "file": file_path, "error": str(e)}


def process_file(file_path: Path, *, auto_forge: bool = False) -> dict:
    """Process a single bounty file: classify, emit event, optionally forge.

    Returns summary dict with verdict and actions taken.
    """
    from anomalon_kernel.application.agents.event_spine import get_event_spine

    logger.info("bounty_processing_start", file=str(file_path))

    # 1. Classify the file
    result = classify_file(file_path)
    verdict = result.get("verdict", "Diamond")
    violations = result.get("violations", [])
    coboundary = result.get("coboundary")
    error = result.get("error")

    coboundary_norm = coboundary.get("coboundary_norm") if coboundary else None

    # 2. Emit classification event
    event = _create_classification_event(
        file_path=str(file_path),
        verdict=verdict,
        violation_count=len(violations),
        coboundary_norm=coboundary_norm,
        error=error,
    )

    spine = get_event_spine()
    spine.emit_fire_and_forget(event)

    logger.info(
        "bounty_classification_complete",
        file=str(file_path),
        verdict=verdict,
        violations=len(violations),
        coboundary_norm=coboundary_norm,
    )

    # 3. Optionally trigger Forge for Coal verdicts
    forge_result = None
    if auto_forge and verdict == "Coal":
        logger.info("bounty_forge_trigger", file=str(file_path), reason="Coal verdict")
        forge_result = asyncio.run(run_forge_on_target(str(file_path)))

    return {
        "file": str(file_path),
        "verdict": verdict,
        "violation_count": len(violations),
        "coboundary_norm": coboundary_norm,
        "forge_triggered": forge_result is not None,
        "forge_result": forge_result,
    }


class BountyFileHandler(FileSystemEventHandler):
    """Watchdog event handler for bounty file changes."""

    def __init__(self, *, auto_forge: bool = False, debounce_seconds: float = 2.0):
        super().__init__()
        self.auto_forge = auto_forge
        self.debounce_seconds = debounce_seconds
        self._last_event_time: dict[str, float] = {}

    def _should_process(self, path: str) -> bool:
        """Check if we should process this file (debounce rapid events)."""
        now = time.time()
        last = self._last_event_time.get(path, 0)
        if now - last < self.debounce_seconds:
            return False
        self._last_event_time[path] = now
        return True

    def _is_bounty_file(self, path: str) -> bool:
        """Check if this is a valid bounty Python file."""
        p = Path(path)
        if p.suffix != ".py":
            return False
        if p.name.startswith("__"):  # Skip __init__.py, __pycache__
            return False
        if p.name.startswith("test_"):  # Skip test files
            return False
        return True

    def on_created(self, event: FileSystemEvent) -> None:
        if event.is_directory:
            return
        if not self._is_bounty_file(event.src_path):
            return
        if not self._should_process(event.src_path):
            return

        logger.info("bounty_file_created", path=event.src_path)
        process_file(Path(event.src_path), auto_forge=self.auto_forge)

    def on_modified(self, event: FileSystemEvent) -> None:
        if event.is_directory:
            return
        if not self._is_bounty_file(event.src_path):
            return
        if not self._should_process(event.src_path):
            return

        logger.info("bounty_file_modified", path=event.src_path)
        process_file(Path(event.src_path), auto_forge=self.auto_forge)


def watch_directory(*, auto_forge: bool = False) -> None:
    """Start watching the hardened_lambdas directory for changes.

    Runs until interrupted (Ctrl+C).
    """
    if not HARDENED_LAMBDAS_DIR.exists():
        logger.error("bounty_directory_not_found", path=str(HARDENED_LAMBDAS_DIR))
        sys.exit(1)

    handler = BountyFileHandler(auto_forge=auto_forge)
    observer = Observer()
    observer.schedule(handler, str(HARDENED_LAMBDAS_DIR), recursive=False)

    logger.info(
        "bounty_pipeline_watching",
        directory=str(HARDENED_LAMBDAS_DIR),
        auto_forge=auto_forge,
    )
    print(f"\n{'='*60}")
    print("BOUNTY PIPELINE TRIGGER")
    print(f"Watching: {HARDENED_LAMBDAS_DIR}")
    print(f"Auto-Forge: {auto_forge}")
    print("Press Ctrl+C to stop")
    print(f"{'='*60}\n")

    observer.start()
    try:
        while True:
            time.sleep(1)
    except KeyboardInterrupt:
        logger.info("bounty_pipeline_stopping")
        observer.stop()
    observer.join()

    logger.info("bounty_pipeline_stopped")


def run_once(file_name: str, *, auto_forge: bool = False) -> dict:
    """Run classification on a specific bounty file (one-shot mode).

    Args:
        file_name: Name of the file in hardened_lambdas/ (e.g., "bounty_030.py")
        auto_forge: If True, trigger Forge for Coal verdicts
    """
    file_path = HARDENED_LAMBDAS_DIR / file_name
    if not file_path.exists():
        # Try with bounty_ prefix
        if not file_name.startswith("bounty_"):
            file_path = HARDENED_LAMBDAS_DIR / f"bounty_{file_name}"
        # Try adding .py extension
        if not file_path.exists() and not file_name.endswith(".py"):
            file_path = HARDENED_LAMBDAS_DIR / f"{file_name}.py"

    if not file_path.exists():
        logger.error("bounty_file_not_found", file=file_name)
        print(f"Error: File not found: {file_name}")
        sys.exit(1)

    return process_file(file_path, auto_forge=auto_forge)


def main() -> None:
    """Main entry point."""
    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s [%(levelname)s] %(message)s",
    )

    parser = argparse.ArgumentParser(
        description="Bounty Pipeline Trigger - Watch hardened_lambdas/ for changes",
    )
    parser.add_argument(
        "--auto-forge",
        action="store_true",
        help="Automatically trigger Forge (LLM rewrite) for Coal verdicts",
    )
    parser.add_argument(
        "--once",
        metavar="FILE",
        help="Run classification on a specific file instead of watching",
    )
    parser.add_argument(
        "--scan-all",
        action="store_true",
        help="Scan all existing bounty files once, then exit",
    )

    args = parser.parse_args()

    if args.once:
        result = run_once(args.once, auto_forge=args.auto_forge)
        print(f"\nResult: {result['verdict']}")
        print(f"Violations: {result['violation_count']}")
        if result.get("coboundary_norm") is not None:
            print(f"Coboundary Norm: {result['coboundary_norm']}")
        if result.get("forge_triggered"):
            print(f"Forge: {result['forge_result']}")
    elif args.scan_all:
        print(f"\nScanning all bounty files in {HARDENED_LAMBDAS_DIR}...")
        results = []
        for py_file in sorted(HARDENED_LAMBDAS_DIR.glob("*.py")):
            if py_file.name.startswith("__") or py_file.name.startswith("test_"):
                continue
            result = process_file(py_file, auto_forge=args.auto_forge)
            results.append(result)

        # Summary
        print(f"\n{'='*60}")
        print("SCAN COMPLETE")
        print(f"{'='*60}")
        verdicts = {"Diamond": 0, "Goo": 0, "Coal": 0}
        for r in results:
            verdicts[r["verdict"]] = verdicts.get(r["verdict"], 0) + 1
        print(f"Diamond: {verdicts['Diamond']}")
        print(f"Goo: {verdicts['Goo']}")
        print(f"Coal: {verdicts['Coal']}")
        print(f"Total: {len(results)}")
    else:
        watch_directory(auto_forge=args.auto_forge)


if __name__ == "__main__":
    main()
