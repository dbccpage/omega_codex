"""Inbound CLI driving adapter for typed workflow compilation."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from ...contracts.typed_capabilities_v1 import canonical_bytes
from ...contracts.typed_workflow_v1 import (
    TypedWorkflowWireV1,
    canonical_workflow_bytes,
)
from ...infrastructure.typed_workflow_compiler import (
    _compile_receipt,
    example_workflow,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, required=True)
    parser.add_argument("--allow-effect", action="append", default=[])
    parser.add_argument("--allow-tool", action="append", default=[])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--emit-example", action="store_true")
    mode.add_argument("--show-schema", action="store_true")
    mode.add_argument("--workflow", type=Path)
    args = parser.parse_args(argv)
    try:
        root = args.repo_root.absolute()
        if args.emit_example:
            raw = canonical_workflow_bytes(example_workflow(root))
        elif args.show_schema:
            raw = canonical_bytes(TypedWorkflowWireV1.model_json_schema())
        else:
            raw = canonical_bytes(
                _compile_receipt(
                    root,
                    args.workflow,
                    frozenset(args.allow_effect),
                    frozenset(args.allow_tool),
                )
            )
        print(raw.decode("ascii"), end="")
    except (ValueError, TypeError, OSError, KeyError) as exc:
        print(f"TYPED_WORKFLOW_REFUSED: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
