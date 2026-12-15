"""Certify the reading ladder's stage changes and compare with the frozen
expectations.

    python tools/lift_check.py            # record_reading's two steps

The verdicts, the report rows and the drift rows are computed by the
native engine (``omega_lifts::level_engine::ladder_cert``).  Prints each
step's verdict (failing conditions by name) and the computed
depth.  Exits 1, naming the condition and its refusal code, when any verdict
differs from ``lifts/record_reading/expect.json`` (``LIFT_VERDICT_DRIFT``);
only a drift row prints a code, so an injection is seen by its code alone.

AuthorityEffect: None
"""

from __future__ import annotations

import sys

from omega_engine_pfp.infrastructure.level_engine.host.context import (
    current_context,
)

ROOT = current_context().runtime_root

from omega_engine_pfp.infrastructure.level_engine.host.research_engine.canon import (
    load_path,  # noqa: E402
)
from omega_engine_pfp.infrastructure.level_engine.host.research_engine.ladder_cert import (  # noqa: E402
    certify_against,
    load_proposals,
)


def main(argv: list[str] | None = None) -> int:
    expected = load_path(ROOT / "lifts" / "record_reading" / "expect.json")
    if not isinstance(expected, dict):
        raise TypeError("expect.json is not a JSON object")
    result, drifted = certify_against(load_proposals(), expected)
    for row in result.report:
        print(row)
    for row in drifted:
        print(row)
    return 1 if drifted else 0


if __name__ == "__main__":
    sys.exit(main())
