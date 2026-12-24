"""God Pipeline CLI entry point.

Usage:
    python -m backend.cli.run_pipeline "Similar Triangles"
    python -m backend.cli.run_pipeline "Similar Triangles" --dry-run

STORY-122-005: Sprint 122.
"""

from __future__ import annotations

import argparse
import asyncio
import logging
import sys

from anomalon_kernel.application.services.service_base import EngineInput
from anomalon_kernel.application.services.god_pipeline import GodPipelineEngine


def build_parser() -> argparse.ArgumentParser:
    """Build the argument parser for the God Pipeline CLI."""
    parser = argparse.ArgumentParser(
        prog="run_pipeline",
        description="Run the God Pipeline: generate, verify, and publish educational content.",
    )
    parser.add_argument(
        "topic",
        type=str,
        help="The lesson topic to generate content for (e.g., 'Similar Triangles')",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        default=False,
        help="Execute stages 1-6, skip PUBLISH, print would-be-published HTML",
    )
    parser.add_argument(
        "--verbose",
        "-v",
        action="store_true",
        default=False,
        help="Enable verbose logging",
    )
    return parser


async def run(args: argparse.Namespace) -> int:
    """Run the God Pipeline with parsed arguments."""
    # Configure logging
    level = logging.DEBUG if args.verbose else logging.INFO
    logging.basicConfig(
        level=level,
        format="%(asctime)s %(levelname)s %(name)s: %(message)s",
    )

    logger = logging.getLogger("god_pipeline")
    logger.info("Starting God Pipeline for topic: %s", args.topic)

    engine = GodPipelineEngine()

    engine_input = EngineInput.create(
        content={"topic": args.topic},
        context={"dry_run": args.dry_run},
    )

    result = await engine.process(engine_input)

    if result.success:
        output = result.result
        logger.info("God Pipeline completed successfully")

        if args.dry_run and isinstance(output, dict):
            html_preview = output.get("html_preview", "")
            if html_preview:
                print("\n=== DRY RUN: Would-be-published HTML ===\n")
                print(html_preview)
                print("\n=== END DRY RUN ===\n")

            print(f"Topic: {output.get('topic', '')}")
            print(f"Meta Description: {output.get('meta_description', '')}")
            print(f"Focus Keyword: {output.get('focus_keyword', '')}")
            print(f"HTML Length: {output.get('html_length', 0)} chars")
            print(f"Images: {len(output.get('image_paths', []))}")
            print(f"Repair Attempts: {output.get('repair_attempts', 0)}")
        elif isinstance(output, dict):
            url = output.get("published_url", "")
            print(f"Published: {url}")

        return 0
    else:
        logger.error("God Pipeline failed: %s", result.error)
        print(f"ERROR: {result.error}", file=sys.stderr)
        return 1


def main() -> None:
    """CLI entry point."""
    parser = build_parser()
    args = parser.parse_args()
    exit_code = asyncio.run(run(args))
    sys.exit(exit_code)


if __name__ == "__main__":
    main()
