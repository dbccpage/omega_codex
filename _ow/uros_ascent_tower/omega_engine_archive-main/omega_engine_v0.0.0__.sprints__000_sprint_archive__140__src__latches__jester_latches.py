"""
Jester Latches — Tier 0 enforcement for Jester arrow output.

Constraints enforced (from sealed Bedrock):
    JESTER_SCHEMA            — output must have ``{report: dict, tags: list}``.
    ALLOWED_TAGS             — all tags must be in the allowed set.
    JESTER_REPORT_MIN_FIELDS — report dict must have at least N keys (R7 defense).
"""
from __future__ import annotations

from typing import Any, Dict, List

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.latch import Score

ALLOWED_TAGS_DEFAULT: frozenset[str] = frozenset(
    {"branch", "attack", "stabilizer"}
)


# ---------------------------------------------------------------------------
# Individual latches
# ---------------------------------------------------------------------------

def prune_schema_ok(obj: Dict[str, Any]) -> Score:
    """Pass iff *obj* has ``report: dict`` and ``tags: list``."""
    ok = (
        isinstance(obj, dict)
        and isinstance(obj.get("report"), dict)
        and isinstance(obj.get("tags"), list)
    )
    return Score.one() if ok else Score.zero()


def allowed_tags(obj: Dict[str, Any], allowed: List[str]) -> Score:
    """Pass iff every tag in ``obj['tags']`` is in *allowed*."""
    tags = obj.get("tags", []) if isinstance(obj, dict) else []
    if not isinstance(tags, list):
        return Score.zero()
    ok = all(t in allowed for t in tags)
    return Score.one() if ok else Score.zero()


def report_min_fields(obj: Dict[str, Any], min_fields: int) -> Score:
    """Pass iff ``len(obj['report']) >= min_fields`` (R7 content-depth)."""
    report = obj.get("report") if isinstance(obj, dict) else None
    if not isinstance(report, dict):
        return Score.zero()
    return Score.one() if len(report) >= min_fields else Score.zero()


# ---------------------------------------------------------------------------
# Suite runner
# ---------------------------------------------------------------------------

def run_jester_suite(
    result_value: Any, ledger: GenesisLedger
) -> Dict[str, str]:
    """Run all Jester latches against *result_value*.

    Returns proofs dict: ``{constraint_name: 'pass' | 'fail'}``.
    """
    obj = result_value if isinstance(result_value, dict) else {}
    proofs: Dict[str, str] = {}

    # Schema check
    s = prune_schema_ok(obj)
    proofs["JESTER_SCHEMA"] = "pass" if s.passed else "fail"

    # Allowed tags from Bedrock
    try:
        raw = ledger.get("ALLOWED_TAGS").bytes.decode("utf-8").split("=")[-1]
        allowed = [x.strip() for x in raw.split(",") if x.strip()]
        if not allowed:
            allowed = list(ALLOWED_TAGS_DEFAULT)
    except KeyError:
        allowed = list(ALLOWED_TAGS_DEFAULT)

    s2 = allowed_tags(obj, allowed)
    proofs["ALLOWED_TAGS"] = "pass" if s2.passed else "fail"

    # Report content depth (R7 hardening)
    min_f: int = 1
    try:
        raw_f = (
            ledger.get("JESTER_REPORT_MIN_FIELDS")
            .bytes.decode("utf-8")
            .split("=")[-1]
        )
        min_f = int(raw_f)
    except (KeyError, ValueError):
        min_f = 1

    s3 = report_min_fields(obj, min_f)
    proofs["JESTER_REPORT_MIN_FIELDS"] = "pass" if s3.passed else "fail"

    return proofs
