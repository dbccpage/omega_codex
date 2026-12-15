"""
ARE / Symmetry Latches — Tier 0 enforcement for ARE arrow output.

Constraints enforced (from sealed Bedrock):
    MIN_SPECIMENS      — proposal must have >= N specimens.
    EVIDENCE_REQUIRED  — proposal must carry non-empty evidence list.
"""
from __future__ import annotations

from typing import Any, Dict

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.latch import Score

# ---------------------------------------------------------------------------
# Individual latches
# ---------------------------------------------------------------------------

def min_specimens(proposal: Dict[str, Any], min_n: int) -> Score:
    """Pass iff ``proposal['specimen_count'] >= min_n``."""
    count = 0
    if isinstance(proposal, dict):
        count = int(proposal.get("specimen_count", 0))
    return Score.one() if count >= min_n else Score.zero()


def evidence_required(proposal: Dict[str, Any]) -> Score:
    """Pass iff ``proposal['evidence']`` is a non-empty list."""
    if not isinstance(proposal, dict):
        return Score.zero()
    evidence = proposal.get("evidence")
    if not isinstance(evidence, list) or len(evidence) == 0:
        return Score.zero()
    return Score.one()


# ---------------------------------------------------------------------------
# Suite runner
# ---------------------------------------------------------------------------

def run_symmetry_suite(
    result_value: Any, ledger: GenesisLedger
) -> Dict[str, str]:
    """Run ARE/Symmetry latches against *result_value*.

    Expects a dict with ``'specimen_count'`` and ``'evidence'`` keys.
    """
    proposal = result_value if isinstance(result_value, dict) else {}
    proofs: Dict[str, str] = {}

    # MIN_SPECIMENS
    min_n: int = 3
    try:
        raw = (
            ledger.get("MIN_SPECIMENS").bytes.decode("utf-8").split("=")[-1]
        )
        min_n = int(raw)
    except (KeyError, ValueError):
        min_n = 3
    s = min_specimens(proposal, min_n)
    proofs["MIN_SPECIMENS"] = "pass" if s.passed else "fail"

    # EVIDENCE_REQUIRED
    try:
        flag = ledger.get("EVIDENCE_REQUIRED").bytes.endswith(b"true")
    except KeyError:
        flag = True
    if flag:
        s2 = evidence_required(proposal)
        proofs["EVIDENCE_REQUIRED"] = "pass" if s2.passed else "fail"

    return proofs
