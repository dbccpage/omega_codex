"""Cohomology certificate verdicts, decided by the native host.

AuthorityEffect: None.

The checks (C011 exact primal/dual feasibility and zero duality gap; C011/C012
scope refusals that must match a defect in the input; C012..C020 SOLVED is
never certified) run in ``omega_solvers::cert_cohomology_c011`` through the
``cohomology_certificate_check`` action. This module only shapes the request
and reads the verdict. An unbound or failing port is a failed verdict, never a
Python fallback.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Mapping

from omega_engine_pfp.domain.ports.pfp_math_port import (
    PfpMathPort,
    PfpMathRefusal,
    get_pfp_math_port,
)

from .models import CertificateCheckResult


def wire_value(value: Any) -> Any:
    """The JSON shape of a case or answer; exact Fractions travel as strings."""
    if isinstance(value, Mapping):
        return {
            "->".join(map(str, k)) if isinstance(k, tuple) else k: wire_value(v)
            for k, v in value.items()
        }
    if isinstance(value, (list, tuple)):
        return [wire_value(item) for item in value]
    if type(value) is Fraction:
        return str(value)
    return value


def check_certificate(
    case_dict: Mapping[str, Any], res_dict: Mapping[str, Any], *, port: PfpMathPort | None = None
) -> CertificateCheckResult:
    """Verify evidence without treating a refusal or an unavailable check as success."""
    try:
        verdict = (port or get_pfp_math_port()).check_cohomology_certificate(
            wire_value(case_dict), wire_value(res_dict)
        )
    except PfpMathRefusal as refusal:
        case_id = "unnamed"
        if isinstance(case_dict, Mapping):
            case_id = str(case_dict.get("case_id") or case_dict.get("id") or "unnamed")
        return CertificateCheckResult(
            case_id=case_id, challenge_id="unknown", passed=False, status="INVALID", error=str(refusal)
        )
    return CertificateCheckResult(
        case_id=str(verdict["case_id"]),
        challenge_id=str(verdict["challenge_id"]),
        passed=verdict["passed"] is True,
        status=str(verdict["status"]),
        error=verdict.get("error"),
    )
