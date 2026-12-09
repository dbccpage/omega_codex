"""Claim Hygiene Linter CLI (U22).

Usage:
    python -m anomalon.omega_engine.operations.frontend.cli.claim_hygiene_cli lint <path-to-doc>
AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import sys

from anomalon.omega_engine.operations.use_cases.claim_hygiene.lint_documents import DocumentLinter


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Claim Hygiene README and Document Linter")
    subparsers = parser.add_subparsers(dest="command", required=True)

    lint_cmd = subparsers.add_parser("lint", help="Lint a Markdown document for claim hygiene")
    lint_cmd.add_argument("path", type=str, help="Path to markdown document to lint")
    lint_cmd.add_argument("--tolerance", type=float, default=0.0, help="Numerical comparison tolerance")

    args = parser.parse_args(argv)

    if args.command == "lint":
        linter = DocumentLinter(tolerance=args.tolerance)
        report = linter.lint_file(args.path)

        if report.passed:
            print(f"[OK] {args.path} passed claim-hygiene lint.")
            return 0
        else:
            print(f"[FAIL] {args.path} has {len(report.findings)} claim-hygiene findings:")
            for f in report.findings:
                print(f"  - [{f.code.value}] ({f.locus}): {f.message}")
            return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
