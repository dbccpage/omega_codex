"""Verify the W01 mathematical correspondence and RC inventory against both source trees."""

from __future__ import annotations

import argparse
import json
from collections.abc import Sequence
from pathlib import Path

from .seat_cover_correspondence import verify_correspondence
from .seat_cover_scope import verify_scope


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("anomalon-root", "codex-root", "correspondence", "scope"):
        parser.add_argument(f"--{flag}", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        correspondence = verify_correspondence(
            args.anomalon_root, args.codex_root, args.correspondence,
        )
        scope = verify_scope(args.anomalon_root, args.scope)
        if correspondence["anomalon_revision"] != scope["anomalon_revision"]:
            raise ValueError("scope and correspondence refer to different Anomalon revisions")
    except (OSError, ValueError) as exc:
        print(json.dumps({"status": "REFUSED", "reason": str(exc), "authority_effect": "None"}))
        return 1
    print(json.dumps({
        "status": "PASS", "correspondence": correspondence, "scope": scope,
        "authority_effect": "None",
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
