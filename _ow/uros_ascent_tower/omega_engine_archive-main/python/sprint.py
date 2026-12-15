#!/usr/bin/env python3
"""
Sprint Construction Orchestrator CLI

A visual command-line interface for orchestrating sprint construction
through the agent working group pipeline.

Usage:
    python -m cli.sprint_orchestrator construct --sprint 032
    python -m cli.sprint_orchestrator resume --sprint 032
    python -m cli.sprint_orchestrator monitor --sprint 032
    python -m cli.sprint_orchestrator metrics --sprint 032
    python -m cli.sprint_orchestrator watch --sprint 032

STORY-023-005: Added watch command for automated workflow execution.
"""

from __future__ import annotations

import argparse
import asyncio
import json
import signal
import sys
import time
from datetime import datetime
from pathlib import Path
from typing import Optional

# STORY-023-005: Graceful shutdown flag
_shutdown_requested = False

# Handle curses import - not available on Windows by default
try:
    import curses

    CURSES_AVAILABLE = True
except ImportError:
    # Try windows-curses
    try:
        import curses

        CURSES_AVAILABLE = True
    except ImportError:
        CURSES_AVAILABLE = False
        curses = None  # type: ignore

from anomalon_kernel.application.services.sdlc.construction import (  # noqa: E402
    CONSTRUCTION_PHASES,
    ConstructionPhase,
    PhaseStatus,
    SprintConstructionOrchestrator,
)

# Status symbols and colors
STATUS_SYMBOLS = {
    PhaseStatus.PENDING: ("PENDING", "[ ]"),
    PhaseStatus.IN_PROGRESS: ("WORKING", "[*]"),
    PhaseStatus.COMPLETED: ("COMPLETE", "[+]"),
    PhaseStatus.FAILED: ("FAILED", "[X]"),
    PhaseStatus.BLOCKED: ("BLOCKED", "[!]"),
}

# Color pair indices
COLOR_DEFAULT = 0
COLOR_GREEN = 1
COLOR_YELLOW = 2
COLOR_RED = 3
COLOR_CYAN = 4
COLOR_WHITE = 5
COLOR_ORANGE = 6  # Will be yellow on terminals without orange


class SprintOrchestratorUI:
    """Curses-based UI for sprint construction orchestration."""

    def __init__(self, orchestrator: SprintConstructionOrchestrator):
        self.orchestrator = orchestrator
        self.stdscr: Optional[curses.window] = None
        self.thinking_lines: list[str] = []
        self.max_thinking_lines = 8
        self.running = False

    def init_colors(self) -> None:
        """Initialize color pairs for the terminal."""
        curses.start_color()
        curses.use_default_colors()

        # Initialize color pairs
        curses.init_pair(COLOR_GREEN, curses.COLOR_GREEN, -1)
        curses.init_pair(COLOR_YELLOW, curses.COLOR_YELLOW, -1)
        curses.init_pair(COLOR_RED, curses.COLOR_RED, -1)
        curses.init_pair(COLOR_CYAN, curses.COLOR_CYAN, -1)
        curses.init_pair(COLOR_WHITE, curses.COLOR_WHITE, -1)
        curses.init_pair(COLOR_ORANGE, curses.COLOR_YELLOW, -1)  # Fallback

    def get_status_color(self, status: PhaseStatus) -> int:
        """Get the color pair for a phase status."""
        colors = {
            PhaseStatus.PENDING: COLOR_WHITE,
            PhaseStatus.IN_PROGRESS: COLOR_YELLOW,
            PhaseStatus.COMPLETED: COLOR_GREEN,
            PhaseStatus.FAILED: COLOR_RED,
            PhaseStatus.BLOCKED: COLOR_ORANGE,
        }
        return curses.color_pair(colors.get(status, COLOR_DEFAULT))

    def draw_header(self, y: int) -> int:
        """Draw the header section."""
        if not self.stdscr:
            return y

        width = curses.COLS - 2
        sprint_code = self.orchestrator.sprint_code

        # Title bar
        title = "  LOGOS SPRINT ORCHESTRATOR v1.0"
        sprint_label = f"Sprint: {sprint_code}  "
        padding = width - len(title) - len(sprint_label)

        self.stdscr.attron(curses.A_BOLD)
        self.stdscr.addstr(y, 1, title)
        self.stdscr.addstr(y, 1 + len(title) + padding, sprint_label)
        self.stdscr.attroff(curses.A_BOLD)

        # Separator
        y += 1
        self.stdscr.addstr(y, 1, "=" * width)

        return y + 1

    def draw_current_phase(self, y: int) -> int:
        """Draw the current phase section."""
        if not self.stdscr or not self.orchestrator.state:
            return y

        state = self.orchestrator.state
        current_phase = state.current_phase
        phases = self.orchestrator.get_phase_order()

        # Calculate phase number
        try:
            phase_num = phases.index(current_phase) + 1
        except ValueError:
            phase_num = len(phases)

        total_phases = len(phases)

        # Phase header
        y += 1
        self.stdscr.addstr(y, 3, f"Phase: {current_phase.value.upper()} ({phase_num}/{total_phases})")

        y += 1
        self.stdscr.addstr(y, 3, "-" * 60)

        return y + 1

    def draw_agent_box(self, y: int) -> int:
        """Draw the current agent status box."""
        if not self.stdscr or not self.orchestrator.state:
            return y

        state = self.orchestrator.state
        current_phase = state.current_phase

        if current_phase == ConstructionPhase.COMPLETE:
            # Show completion message
            y += 1
            self.stdscr.attron(curses.color_pair(COLOR_GREEN) | curses.A_BOLD)
            self.stdscr.addstr(y, 3, "Construction Complete!")
            self.stdscr.attroff(curses.color_pair(COLOR_GREEN) | curses.A_BOLD)
            return y + 2

        config = self.orchestrator.get_phase_config(current_phase)
        result = state.phase_results.get(current_phase.value)

        status = result.status if result else PhaseStatus.PENDING
        status_text, status_symbol = STATUS_SYMBOLS[status]

        # Agent info box
        y += 1
        self.stdscr.addstr(y, 3, f"Agent: {config.agent_code}")

        # Status with color
        y += 1
        self.stdscr.addstr(y, 3, "Status: ")
        self.stdscr.attron(self.get_status_color(status))
        self.stdscr.addstr(f"{status_text} {status_symbol}")
        self.stdscr.attroff(self.get_status_color(status))

        # Timing
        if result and result.started_at:
            y += 1
            started_str = result.started_at.strftime("%H:%M:%S")
            self.stdscr.addstr(y, 3, f"Started: {started_str}")

            if result.status == PhaseStatus.IN_PROGRESS:
                elapsed = (datetime.utcnow() - result.started_at).total_seconds()
                mins, secs = divmod(int(elapsed), 60)
                y += 1
                self.stdscr.addstr(y, 3, f"Duration: {mins:02d}:{secs:02d}")
            elif result.completed_at:
                y += 1
                duration = result.duration_seconds
                mins, secs = divmod(int(duration), 60)
                self.stdscr.addstr(y, 3, f"Duration: {mins:02d}:{secs:02d}")

        return y + 2

    def draw_thinking_section(self, y: int) -> int:
        """Draw the thinking aloud section."""
        if not self.stdscr:
            return y

        y += 1
        self.stdscr.attron(curses.A_BOLD)
        self.stdscr.addstr(y, 3, "Thinking Aloud:")
        self.stdscr.attroff(curses.A_BOLD)

        y += 1
        self.stdscr.addstr(y, 3, "-" * 50)

        # Show recent thinking lines
        y += 1
        if self.thinking_lines:
            for line in self.thinking_lines[-self.max_thinking_lines :]:
                self.stdscr.attron(curses.color_pair(COLOR_CYAN))
                # Truncate if too long
                max_width = curses.COLS - 8
                display_line = f"> {line}"[:max_width]
                self.stdscr.addstr(y, 3, display_line)
                self.stdscr.attroff(curses.color_pair(COLOR_CYAN))
                y += 1
        else:
            self.stdscr.addstr(y, 3, "> Waiting...")
            y += 1

        return y + 1

    def draw_progress_bar(self, y: int) -> int:
        """Draw the overall progress bar."""
        if not self.stdscr:
            return y

        summary = self.orchestrator.get_progress_summary()
        completed = summary.get("phases_completed", 0)
        total = summary.get("phases_total", 7)
        percent = summary.get("progress_percent", 0)

        y += 1
        self.stdscr.addstr(y, 3, "Progress:")

        # Draw progress bar
        bar_width = 40
        filled = int((completed / total) * bar_width)

        bar = "[" + "#" * filled + "." * (bar_width - filled) + "]"
        y += 1
        self.stdscr.addstr(y, 3, bar)
        self.stdscr.addstr(f" {percent}% - Phase {completed}/{total}")

        return y + 2

    def draw_phase_summary(self, y: int) -> int:
        """Draw the summary of all phases."""
        if not self.stdscr or not self.orchestrator.state:
            return y

        state = self.orchestrator.state

        y += 1
        self.stdscr.addstr(y, 1, "=" * (curses.COLS - 2))

        y += 1
        self.stdscr.attron(curses.A_BOLD)
        self.stdscr.addstr(y, 3, "Phase Summary:")
        self.stdscr.attroff(curses.A_BOLD)

        y += 1
        # Headers
        self.stdscr.addstr(y, 3, f"{'#':<3} {'Phase':<15} {'Agent':<25} {'Status':<12} {'Duration':<10}")

        y += 1
        for i, config in enumerate(CONSTRUCTION_PHASES, 1):
            phase = config.phase
            result = state.phase_results.get(phase.value)

            status = result.status if result else PhaseStatus.PENDING
            status_text, _ = STATUS_SYMBOLS[status]

            # Duration
            if result and result.duration_seconds > 0:
                mins, secs = divmod(int(result.duration_seconds), 60)
                duration_str = f"{mins:02d}:{secs:02d}"
            elif result and result.status == PhaseStatus.IN_PROGRESS:
                elapsed = (datetime.utcnow() - result.started_at).total_seconds()
                mins, secs = divmod(int(elapsed), 60)
                duration_str = f"{mins:02d}:{secs:02d}"
            else:
                duration_str = "--:--"

            # Build line
            y += 1
            self.stdscr.addstr(y, 3, f"{i:<3} {phase.value:<15} {config.agent_code:<25} ")

            # Status with color
            self.stdscr.attron(self.get_status_color(status))
            self.stdscr.addstr(f"{status_text:<12}")
            self.stdscr.attroff(self.get_status_color(status))

            self.stdscr.addstr(f" {duration_str:<10}")

        return y + 2

    def draw_footer(self, y: int) -> int:
        """Draw the footer with commands."""
        if not self.stdscr:
            return y

        y += 1
        self.stdscr.addstr(y, 1, "=" * (curses.COLS - 2))

        y += 1
        self.stdscr.addstr(y, 3, "Commands: [r]estart phase | [s]kip | [p]ause | [q]uit | [m]etrics | [i]ssues")

        return y + 1

    def draw_screen(self) -> None:
        """Draw the entire screen."""
        if not self.stdscr:
            return

        self.stdscr.clear()

        # Draw border
        self.stdscr.border()

        y = 1
        y = self.draw_header(y)
        y = self.draw_current_phase(y)
        y = self.draw_agent_box(y)
        y = self.draw_thinking_section(y)
        y = self.draw_progress_bar(y)
        y = self.draw_phase_summary(y)
        y = self.draw_footer(y)

        self.stdscr.refresh()

    def add_thinking(self, message: str) -> None:
        """Add a thinking message to the display."""
        timestamp = datetime.utcnow().strftime("%H:%M:%S")
        self.thinking_lines.append(f"[{timestamp}] {message}")

        # Keep list bounded
        if len(self.thinking_lines) > 100:
            self.thinking_lines = self.thinking_lines[-50:]

        self.draw_screen()

    def run(self, stdscr: curses.window) -> None:
        """Main UI loop."""
        self.stdscr = stdscr
        self.running = True

        # Setup
        curses.curs_set(0)  # Hide cursor
        self.init_colors()
        stdscr.nodelay(True)  # Non-blocking input
        stdscr.timeout(100)  # 100ms refresh

        # Register callbacks
        self.orchestrator.on_thinking(self.add_thinking)
        self.orchestrator.on_phase_start(lambda config: self.add_thinking(f"Starting phase: {config.phase.value}"))
        self.orchestrator.on_phase_complete(
            lambda result: self.add_thinking(f"Completed {result.phase.value}: {result.status.value}")
        )
        self.orchestrator.on_issue(lambda issue: self.add_thinking(f"ISSUE: {issue}"))

        # Main loop
        while self.running:
            self.draw_screen()

            # Handle input
            try:
                key = stdscr.getch()
                if key == ord("q"):
                    self.running = False
                elif key == ord("m"):
                    self.show_metrics()
                elif key == ord("i"):
                    self.show_issues()
            except curses.error:
                pass

            time.sleep(0.1)

    def show_metrics(self) -> None:
        """Display metrics in a popup."""
        if not self.stdscr:
            return

        metrics = self.orchestrator.get_metrics_report()

        # Create a simple popup
        height, width = 20, 60
        start_y = (curses.LINES - height) // 2
        start_x = (curses.COLS - width) // 2

        popup = curses.newwin(height, width, start_y, start_x)
        popup.border()
        popup.addstr(1, 2, "Metrics Report", curses.A_BOLD)
        popup.addstr(2, 2, "-" * (width - 4))

        y = 3
        popup.addstr(y, 2, f"Sprint: {metrics.get('sprint_code', 'N/A')}")
        y += 1
        popup.addstr(y, 2, f"Status: {metrics.get('construction_status', 'N/A')}")
        y += 1
        popup.addstr(y, 2, f"Total Duration: {metrics.get('total_duration_minutes', 0):.1f} min")
        y += 1
        popup.addstr(y, 2, f"Issues: {len(metrics.get('issues', []))}")

        y += 2
        popup.addstr(y, 2, "Press any key to close...")

        popup.refresh()
        popup.nodelay(False)
        popup.getch()

    def show_issues(self) -> None:
        """Display issues in a popup."""
        if not self.stdscr or not self.orchestrator.state:
            return

        issues = self.orchestrator.state.issues

        height, width = 20, 70
        start_y = (curses.LINES - height) // 2
        start_x = (curses.COLS - width) // 2

        popup = curses.newwin(height, width, start_y, start_x)
        popup.border()
        popup.addstr(1, 2, f"Issues ({len(issues)})", curses.A_BOLD)
        popup.addstr(2, 2, "-" * (width - 4))

        y = 3
        if issues:
            for issue in issues[:10]:  # Show max 10
                # Truncate long issues
                display = issue[: width - 6]
                popup.addstr(y, 2, f"- {display}")
                y += 1
        else:
            popup.addstr(y, 2, "No issues recorded.")

        y = height - 2
        popup.addstr(y, 2, "Press any key to close...")

        popup.refresh()
        popup.nodelay(False)
        popup.getch()


class SimpleTextUI:
    """Simple text-based fallback UI for when curses is not available."""

    def __init__(self, orchestrator: SprintConstructionOrchestrator):
        self.orchestrator = orchestrator
        self.thinking_lines: list[str] = []

    def add_thinking(self, message: str) -> None:
        """Add a thinking message."""
        timestamp = datetime.utcnow().strftime("%H:%M:%S")
        print(f"  > [{timestamp}] {message}")
        self.thinking_lines.append(message)

    def display_progress(self) -> None:
        """Display current progress."""
        summary = self.orchestrator.get_progress_summary()
        print("\n" + "=" * 60)
        print(f"Sprint {summary['sprint_code']} Construction Progress")
        print("=" * 60)
        print(f"Status: {summary['status']}")
        print(f"Phase: {summary['current_phase']} ({summary['phases_completed']}/{summary['phases_total']})")
        print(f"Progress: {summary['progress_percent']}%")

        if self.orchestrator.state:
            print("\nPhase Summary:")
            print("-" * 60)
            for config in CONSTRUCTION_PHASES:
                result = self.orchestrator.state.phase_results.get(config.phase.value)
                status = result.status.value if result else "pending"
                status_symbol = "[+]" if status == "completed" else "[*]" if status == "in_progress" else "[ ]"
                print(f"  {status_symbol} {config.phase.value:<15} ({config.agent_code})")
        print("=" * 60 + "\n")

    def run(self) -> None:
        """Run in simple text mode."""
        # Register callbacks
        self.orchestrator.on_thinking(self.add_thinking)
        self.orchestrator.on_phase_start(lambda config: self.add_thinking(f"Starting phase: {config.phase.value}"))
        self.orchestrator.on_phase_complete(
            lambda result: self.add_thinking(f"Completed {result.phase.value}: {result.status.value}")
        )

        print("\n[Simple Text Mode - curses not available]")
        self.display_progress()
        print("Construction initialized. State will be saved to construction_state.json")
        print("Press Ctrl+C to exit.\n")

        # Simple display loop
        try:
            while True:
                time.sleep(1)
        except KeyboardInterrupt:
            print("\nExiting...")


def run_construction(args: argparse.Namespace) -> int:
    """Run the sprint construction process."""
    sprint_code = args.sprint
    output_dir = Path(args.output) if args.output else Path(f"./sprints/{sprint_code}/sprint_construction")
    backlog_dir = Path(args.backlog) if args.backlog else Path("./backlog")

    print(f"Initializing sprint construction for Sprint {sprint_code}...")
    print(f"Output directory: {output_dir}")

    orchestrator = SprintConstructionOrchestrator(
        sprint_code=sprint_code,
        output_dir=output_dir,
        backlog_dir=backlog_dir,
    )

    # Initialize new construction
    orchestrator.initialize()

    # Run the appropriate UI based on curses availability
    if CURSES_AVAILABLE:
        ui = SprintOrchestratorUI(orchestrator)
        try:
            curses.wrapper(ui.run)
        except KeyboardInterrupt:
            print("\nConstruction interrupted.")
            return 1
    else:
        ui = SimpleTextUI(orchestrator)
        ui.run()

    print(f"\nConstruction state saved to: {output_dir}/construction_state.json")
    return 0


def run_resume(args: argparse.Namespace) -> int:
    """Resume an interrupted construction."""
    sprint_code = args.sprint
    output_dir = Path(args.output) if args.output else Path(f"./sprints/{sprint_code}/sprint_construction")

    print(f"Resuming sprint construction for Sprint {sprint_code}...")

    orchestrator = SprintConstructionOrchestrator(
        sprint_code=sprint_code,
        output_dir=output_dir,
    )

    # Load existing state
    state = orchestrator.load_state()
    if not state:
        print(f"Error: No saved state found in {output_dir}")
        return 1

    print(f"Resuming from phase: {state.current_phase.value}")

    # Run the appropriate UI
    if CURSES_AVAILABLE:
        ui = SprintOrchestratorUI(orchestrator)
        try:
            curses.wrapper(ui.run)
        except KeyboardInterrupt:
            print("\nConstruction interrupted.")
            return 1
    else:
        ui = SimpleTextUI(orchestrator)
        ui.run()

    return 0


def run_monitor(args: argparse.Namespace) -> int:
    """Monitor an ongoing construction (read-only)."""
    sprint_code = args.sprint
    output_dir = Path(args.output) if args.output else Path(f"./sprints/{sprint_code}/sprint_construction")

    orchestrator = SprintConstructionOrchestrator(
        sprint_code=sprint_code,
        output_dir=output_dir,
    )

    state = orchestrator.load_state()
    if not state:
        print(f"No construction found for Sprint {sprint_code}")
        return 1

    # Run the appropriate UI
    if CURSES_AVAILABLE:
        ui = SprintOrchestratorUI(orchestrator)
        try:
            curses.wrapper(ui.run)
        except KeyboardInterrupt:
            pass
    else:
        ui = SimpleTextUI(orchestrator)
        ui.display_progress()
        print("\n[Monitor mode - displaying current state]")

    return 0


def run_metrics(args: argparse.Namespace) -> int:
    """Display metrics for a construction."""
    sprint_code = args.sprint
    output_dir = Path(args.output) if args.output else Path(f"./sprints/{sprint_code}/sprint_construction")

    orchestrator = SprintConstructionOrchestrator(
        sprint_code=sprint_code,
        output_dir=output_dir,
    )

    state = orchestrator.load_state()
    if not state:
        print(f"No construction found for Sprint {sprint_code}")
        return 1

    metrics = orchestrator.get_metrics_report()

    if args.format == "json":
        print(json.dumps(metrics, indent=2))
    else:
        # Markdown format
        print(f"# Sprint {sprint_code} Construction Metrics\n")
        print(f"**Status:** {metrics['construction_status']}")
        print(f"**Total Duration:** {metrics['total_duration_minutes']:.1f} minutes")
        print(f"**Started:** {metrics['started_at']}")
        print(f"**Current Phase:** {metrics['current_phase']}")
        print()

        print("## Phase Details\n")
        print("| Phase | Agent | Status | Duration |")
        print("|-------|-------|--------|----------|")
        for phase in metrics["phases"]:
            duration = f"{phase['duration_seconds']:.0f}s"
            print(f"| {phase['phase']} | {phase['agent_code']} | {phase['status']} | {duration} |")

        if metrics["issues"]:
            print("\n## Issues\n")
            for issue in metrics["issues"]:
                print(f"- {issue}")

    return 0


def _handle_shutdown(signum: int, frame) -> None:
    """Handle SIGINT/SIGTERM for graceful shutdown."""
    global _shutdown_requested
    _shutdown_requested = True
    print("\n[!] Shutdown requested, finishing current command...")


async def _poll_and_execute_commands(sprint_code: str, interval: int, verbose: bool) -> int:
    """Poll for pending commands and execute them.

    STORY-023-005: Automated workflow command execution.
    Uses the existing CommandWorker infrastructure for proper command dispatch.
    """
    # Import worker infrastructure
    try:
        from anomalon_kernel.application.agents.worker import create_worker
    except ImportError as e:
        print(f"Error: Could not import worker module: {e}")
        return 1

    print(f"[*] Starting watcher for Sprint {sprint_code}")
    print(f"[*] Poll interval: {interval} seconds")
    print("[*] Press Ctrl+C to stop")
    print("-" * 60)

    try:
        # Create worker with custom poll interval
        worker = await create_worker(poll_interval=interval)

        if verbose:
            print(f"[{datetime.now().strftime('%H:%M:%S')}] Worker initialized with {interval}s poll interval")

        async def monitored_run():
            """Run worker while monitoring shutdown flag."""
            while not _shutdown_requested and worker._running:
                await asyncio.sleep(0.5)
            worker._running = False

        # Run worker and shutdown monitor concurrently
        monitor_task = asyncio.create_task(monitored_run())

        try:
            # Start worker (this blocks until shutdown)
            await worker.start()
        finally:
            monitor_task.cancel()
            try:
                await monitor_task
            except asyncio.CancelledError:
                pass

        print("-" * 60)
        print(f"[*] Watcher stopped. Commands processed: {worker.commands_processed}, Failed: {worker.commands_failed}")
        return 0

    except Exception as e:
        print(f"[{datetime.now().strftime('%H:%M:%S')}] Error running worker: {e}")
        if verbose:
            import traceback

            traceback.print_exc()
        return 1


def run_watch(args: argparse.Namespace) -> int:
    """Run the watcher to poll and execute workflow commands.

    STORY-023-005: CLI watcher command for automated workflow execution.
    """
    global _shutdown_requested
    _shutdown_requested = False

    sprint_code = args.sprint
    interval = args.interval
    verbose = args.verbose

    # Setup signal handlers for graceful shutdown
    signal.signal(signal.SIGINT, _handle_shutdown)
    signal.signal(signal.SIGTERM, _handle_shutdown)

    print(f"\n{'=' * 60}")
    print(f"  LOGOS Workflow Watcher - Sprint {sprint_code}")
    print(f"{'=' * 60}\n")

    # Run the async polling loop
    try:
        return asyncio.run(_poll_and_execute_commands(sprint_code, interval, verbose))
    except KeyboardInterrupt:
        print("\n[!] Interrupted")
        return 0


def main() -> int:
    """Main entry point."""
    parser = argparse.ArgumentParser(
        description="Sprint Construction Orchestrator CLI",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
Examples:
  python -m cli.sprint_orchestrator construct --sprint 032
  python -m cli.sprint_orchestrator resume --sprint 032
  python -m cli.sprint_orchestrator monitor --sprint 032
  python -m cli.sprint_orchestrator metrics --sprint 032 --format json
  python -m cli.sprint_orchestrator watch --sprint 032 --interval 30
        """,
    )

    subparsers = parser.add_subparsers(dest="command", help="Command to run")

    # Construct command
    construct_parser = subparsers.add_parser("construct", help="Start new sprint construction")
    construct_parser.add_argument("--sprint", "-s", required=True, help="Sprint code (e.g., 032)")
    construct_parser.add_argument("--output", "-o", help="Output directory for construction files")
    construct_parser.add_argument("--backlog", "-b", help="Backlog directory with items to process")
    construct_parser.set_defaults(func=run_construction)

    # Resume command
    resume_parser = subparsers.add_parser("resume", help="Resume interrupted construction")
    resume_parser.add_argument("--sprint", "-s", required=True, help="Sprint code to resume")
    resume_parser.add_argument("--output", "-o", help="Output directory with saved state")
    resume_parser.set_defaults(func=run_resume)

    # Monitor command
    monitor_parser = subparsers.add_parser("monitor", help="Monitor ongoing construction (read-only)")
    monitor_parser.add_argument("--sprint", "-s", required=True, help="Sprint code to monitor")
    monitor_parser.add_argument("--output", "-o", help="Output directory to monitor")
    monitor_parser.set_defaults(func=run_monitor)

    # Metrics command
    metrics_parser = subparsers.add_parser("metrics", help="Display construction metrics")
    metrics_parser.add_argument("--sprint", "-s", required=True, help="Sprint code")
    metrics_parser.add_argument("--output", "-o", help="Output directory with construction data")
    metrics_parser.add_argument("--format", "-f", choices=["json", "md"], default="md", help="Output format")
    metrics_parser.set_defaults(func=run_metrics)

    # Watch command (STORY-023-005)
    watch_parser = subparsers.add_parser("watch", help="Watch and execute pending workflow commands")
    watch_parser.add_argument("--sprint", "-s", required=True, help="Sprint code to watch")
    watch_parser.add_argument("--interval", "-i", type=int, default=30, help="Poll interval in seconds (default: 30)")
    watch_parser.add_argument("--verbose", "-v", action="store_true", help="Show verbose output")
    watch_parser.set_defaults(func=run_watch)

    args = parser.parse_args()

    if not args.command:
        parser.print_help()
        return 1

    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
