"""CLI entry points for Anomalon backend.

Sprint 122: God Pipeline CLI.
Phase 3 Kernel Crystallization: Unified `ak` CLI.

Usage:
    ak woland crystallize
    ak sprint run --dir .anomalon/sprints/160
    ak pipeline god "Similar Triangles"
"""

from backend.cli.main import main

__all__ = ["main"]
