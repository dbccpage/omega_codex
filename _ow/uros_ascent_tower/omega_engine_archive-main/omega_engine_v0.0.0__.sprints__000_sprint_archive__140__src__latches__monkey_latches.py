"""
Monkey Latches — Tier 0 enforcement for Monkey arrow output.

Constraints enforced (from sealed Bedrock):
    MONKEY_LOCAL_ONLY   — all patch scopes must be ``"local"``.
    MONKEY_PATCH_COUNT  — exact number of patches must match ``k``.
    MONKEY_MIN_PATCHES  — at least 1 patch required (anti-vacuity R12).
    LAMBDA_RANGE        — all lambda_ids in ``[lo..hi]``.
"""
from __future__ import annotations

from typing import Any, Dict, List

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.latch import Score

# ---------------------------------------------------------------------------
# Individual latches
# ---------------------------------------------------------------------------

def local_only(patches: List[Dict[str, Any]]) -> Score:
    """Pass iff every patch has ``scope == 'local'``."""
    if not patches:
        return Score.zero()  # R12: empty list is a fail
    try:
        ok = all(p.get("scope") == "local" for p in patches)
    except (TypeError, AttributeError):
        ok = False
    return Score.one() if ok else Score.zero()


def exact_patch_count(patches: List[Dict[str, Any]], k: int) -> Score:
    """Pass iff ``len(patches) == k``."""
    return Score.one() if len(patches) == int(k) else Score.zero()


def min_patch_count(patches: List[Dict[str, Any]], minimum: int) -> Score:
    """Pass iff ``len(patches) >= minimum``."""
    return Score.one() if len(patches) >= int(minimum) else Score.zero()


def lambda_allowlist(
    patches: List[Dict[str, Any]], lo: int, hi: int
) -> Score:
    """Pass iff every patch has ``lo <= lambda_id <= hi``."""
    if not patches:
        return Score.zero()  # R12: empty list is a fail
    try:
        ok = all(lo <= int(p.get("lambda_id", -1)) <= hi for p in patches)
    except (TypeError, ValueError):
        ok = False
    return Score.one() if ok else Score.zero()


# ---------------------------------------------------------------------------
# Suite runner — reads Bedrock constants
# ---------------------------------------------------------------------------

def run_monkey_suite(
    result_value: Any, ledger: GenesisLedger
) -> Dict[str, str]:
    """Run all Monkey latches against *result_value*.

    Expects ``result_value`` to be a dict with ``'patches': [...]``.
    Returns a proofs dict: ``{constraint_name: 'pass' | 'fail'}``.
    """
    patches: List[Dict[str, Any]] = []
    if isinstance(result_value, dict):
        patches = result_value.get("patches", [])

    proofs: Dict[str, str] = {}

    # MONKEY_LOCAL_ONLY
    try:
        local_required = ledger.get("MONKEY_LOCAL_ONLY").bytes.endswith(
            b"true"
        )
    except KeyError:
        local_required = False
    if local_required:
        s = local_only(patches)
        proofs["MONKEY_LOCAL_ONLY"] = "pass" if s.passed else "fail"

    # MONKEY_PATCH_COUNT
    k: int | None = None
    try:
        raw = ledger.get("MONKEY_PATCH_COUNT").bytes.decode("utf-8")
        k = int(raw.split("=")[-1])
    except (KeyError, ValueError):
        k = None
    if k is not None:
        s = exact_patch_count(patches, k)
        proofs["MONKEY_PATCH_COUNT"] = "pass" if s.passed else "fail"

    # MONKEY_MIN_PATCHES
    minimum: int | None = None
    try:
        raw_min = ledger.get("MONKEY_MIN_PATCHES").bytes.decode("utf-8")
        minimum = int(raw_min.split("=")[-1])
    except (KeyError, ValueError):
        minimum = None
    if minimum is not None:
        s = min_patch_count(patches, minimum)
        proofs["MONKEY_MIN_PATCHES"] = "pass" if s.passed else "fail"

    # LAMBDA_RANGE
    lo, hi = 1, 420
    try:
        rng = ledger.get("LAMBDA_RANGE").bytes.decode("utf-8").split("=")[-1]
        lo_s, hi_s = rng.split("..")
        lo, hi = int(lo_s), int(hi_s)
    except (KeyError, ValueError):
        # If the key is missing or the value is malformed, keep the default range (1..420).
        pass
    s = lambda_allowlist(patches, lo, hi)
    proofs["LAMBDA_RANGE"] = "pass" if s.passed else "fail"

    return proofs
