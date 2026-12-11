"""Command-line composition root for contract import-boundary audits."""

from __future__ import annotations

import argparse
import json
from collections.abc import Iterable

from .filesystem import audit_contract_import_boundary


def main(argv: Iterable[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Audit Python source for deleted contract namespaces and foundations."
    )
    parser.add_argument(
        "--repo-root",
        required=True,
        help="exact repository or source root to audit",
    )
    parser.add_argument(
        "--path",
        action="append",
        dest="paths",
        help="audit only this path relative to --repo-root; may be repeated",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)
    report = audit_contract_import_boundary(args.repo_root, paths=args.paths)
    print(json.dumps(report.to_dict(), indent=2, sort_keys=True))
    return 0 if report.is_clean else 1
