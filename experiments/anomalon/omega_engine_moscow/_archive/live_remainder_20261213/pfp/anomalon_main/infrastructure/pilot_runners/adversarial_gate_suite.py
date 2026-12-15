"""Demo SN 000 Runner: S(n) Adversarial Machine Gate Benchmark Suite.

AuthorityEffect: None.
"""

from __future__ import annotations

import time
from typing import List

from ...domain.stages.demos import CheckResult, DemoRunReceipt, DemoSpec
from ...domain.ports.pfp_tower_port import get_pfp_tower_port


def run_demo_sn_000(spec: DemoSpec) -> DemoRunReceipt:
    start_time = time.perf_counter()
    # The S(0)-S(6) checks run in the Rust host (`pfp_sn_stage_checks`).
    checks: List[CheckResult] = [
        CheckResult(
            name=row["name"],
            passed=row["passed"] is True,
            observed=str(row["observed"]),
            expected=str(row["expected"]),
        )
        for row in get_pfp_tower_port().sn_checks()["checks"]
    ]

    duration = time.perf_counter() - start_time
    all_passed = all(c.passed for c in checks)

    return DemoRunReceipt(
        demo_id=spec.id,
        runner_id="runner_sn_000_adversarial",
        all_passed=all_passed,
        checks=checks,
        duration_sec=duration,
        terminal_status="Exact" if all_passed else "Refused",
        receipt_sha256="",
        authority_effect="None",
    )
