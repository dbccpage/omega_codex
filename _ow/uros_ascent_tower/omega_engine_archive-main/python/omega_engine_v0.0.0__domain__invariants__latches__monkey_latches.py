"""
--- yaml
title: monkey_latches
file_name: monkey_latches.py
file_location: ~/anomalon/anomalon_kernel/invariant/latches/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import json
from functools import lru_cache
from pathlib import Path
from typing import Any, Dict, List

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.latch import Score

# ---------------------------------------------------------------------------
# Lambda Registry loader (cached)
# ---------------------------------------------------------------------------


@lru_cache(maxsize=1)
def _load_lambda_registry() -> frozenset[int]:
    """Load valid lambda_ids from the registry JSONL file.

    The file has a YAML header delimited by ``---`` lines, followed by
    one JSON object per line, each containing a ``lambda_id`` field.
    """
    # design_rules_document_v000 §§9,11: lambda_registry → .hardened_lambdas/
    registry_path = Path(__file__).resolve().parents[2] / ".intelligence" / ".knowledge" / ".hardened_lambdas" / "lambda_registry.jsonl"
    if not registry_path.exists():
        return frozenset()
    ids: set[int] = set()
    in_header = False
    for line in registry_path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if stripped == "---" or stripped.startswith("--- "):
            in_header = not in_header
            continue
        if in_header or not stripped or stripped.startswith("#"):
            continue
        try:
            entry = json.loads(stripped)
            if "lambda_id" in entry:
                ids.add(int(entry["lambda_id"]))
        except (json.JSONDecodeError, TypeError, ValueError):
            continue
    return frozenset(ids)


def validate_lambda_in_registry(lambda_id: int) -> bool:
    """Return *True* iff *lambda_id* exists in the Lambda Registry."""
    return lambda_id in _load_lambda_registry()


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


def lambda_allowlist(patches: List[Dict[str, Any]], lo: int, hi: int) -> Score:
    """Pass iff every patch has ``lo <= lambda_id <= hi``."""
    if not patches:
        return Score.zero()  # R12: empty list is a fail
    try:
        ok = all(lo <= int(p.get("lambda_id", -1)) <= hi for p in patches)
    except (TypeError, ValueError):
        ok = False
    return Score.one() if ok else Score.zero()


def lambda_in_registry(patches: List[Dict[str, Any]]) -> Score:
    """Pass iff every patch's ``lambda_id`` exists in the Lambda Registry."""
    if not patches:
        return Score.zero()  # R12: empty list is a fail
    registry = _load_lambda_registry()
    if not registry:
        return Score.zero()  # No registry loaded — cannot validate
    try:
        ok = all(int(p.get("lambda_id", -1)) in registry for p in patches)
    except (TypeError, ValueError):
        ok = False
    return Score.one() if ok else Score.zero()


# ---------------------------------------------------------------------------
# Suite runner — reads Bedrock constants
# ---------------------------------------------------------------------------


def run_monkey_suite(result_value: Any, ledger: GenesisLedger) -> Dict[str, str]:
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
        local_required = ledger.get("MONKEY_LOCAL_ONLY").bytes.endswith(b"true")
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
        pass
    s = lambda_allowlist(patches, lo, hi)
    proofs["LAMBDA_RANGE"] = "pass" if s.passed else "fail"

    # LAMBDA_IN_REGISTRY — every lambda_id must exist in the registry
    s = lambda_in_registry(patches)
    proofs["LAMBDA_IN_REGISTRY"] = "pass" if s.passed else "fail"

    return proofs
