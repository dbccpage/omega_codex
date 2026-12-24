"""Fixture swarm for Algorithm Prime 000 (no paid LLM).

Begemot / Koroviev / Woland mock loop with max 10 rounds.
AuthorityEffect: None. Does not solve FSP or MUB.
"""

from __future__ import annotations

import json
from copy import deepcopy
from pathlib import Path
from typing import Any, Dict, List, Tuple

MAX_ROUNDS = 10
REQUIRED_EARLY = ("carrier", "primitive_difference", "zero_rel")


def _missing_early(slots: Dict[str, Any]) -> List[str]:
    bad: List[str] = []
    for k in REQUIRED_EARLY:
        v = slots.get(k)
        if v is None or (
            isinstance(v, str) and (not v.strip() or v.startswith("MISSING"))
        ):
            bad.append(k)
    return bad


def hella_hygiene(packet: Dict[str, Any]) -> List[str]:
    issues: List[str] = []
    if packet.get("authority_effect") != "None":
        issues.append("authority_effect must be None")
    if packet.get("schema_version") != "omega.algorithm_prime_000.packet.v0":
        issues.append("schema_version mismatch")
    return issues


def begemot_generate(
    packet: Dict[str, Any], critique: List[str] | None = None
) -> Dict[str, Any]:
    """Attach repair notes; never claim solve."""
    p = deepcopy(packet)
    slots = p.setdefault("slots", {})
    if critique:
        prev = slots.get("structure_search") or ""
        slots["structure_search"] = (
            prev + " | begemot_repair: " + "; ".join(critique[:5])
        )
    p.setdefault("nonclaims", [])
    for nc in (
        "Does not solve general FSP",
        "Does not prove MUB(6)=3",
        "AuthorityEffect None",
    ):
        if nc not in p["nonclaims"]:
            p["nonclaims"].append(nc)
    return p


def koroviev_critique(packet: Dict[str, Any]) -> List[str]:
    findings: List[str] = []
    slots = packet.get("slots") or {}
    early = _missing_early(slots)
    if early:
        findings.append("MISSING_EARLY_SLOTS: " + ",".join(early))
    co = slots.get("cochain")
    if (
        isinstance(co, str)
        and "C0" in co.upper()
        and "justif" not in co.lower()
        and "MISSING" not in co
        and "when justified" not in co.lower()
    ):
        findings.append("COCHAIN_WITHOUT_JUSTIFICATION_NOTE")
    lit = slots.get("literature_compare")
    term = (packet.get("terminal") or {}).get("kind")
    if lit and term in (None, "Pending") and "ONLY after" not in str(lit):
        findings.append("LITERATURE_BEFORE_TERMINAL")
    blob = json.dumps(packet).lower()
    if "solved the fermion" in blob or "defeats np" in blob:
        findings.append("OVERCLAIM_FSP")
    if "mub(6)=3" in blob and "open" not in blob:
        findings.append("OVERCLAIM_MUB")
    if packet.get("authority_effect") not in (None, "None"):
        findings.append("AUTHORITY_EFFECT_NON_NONE")
    phi, g2 = slots.get("phi1"), slots.get("gamma2")
    if phi and g2 and str(phi) == str(g2) and "PENDING" not in str(phi):
        findings.append("PHI1_GAMMA2_CONFLATED")
    return findings


def woland_decide(packet: Dict[str, Any], findings: List[str], round_i: int) -> str:
    if any(f.startswith("OVERCLAIM") for f in findings):
        return "REFUSE"
    if findings and round_i < MAX_ROUNDS:
        return "CONTINUE"
    if findings:
        return "OPEN_RESIDUAL"
    term = (packet.get("terminal") or {}).get("kind")
    if term in ("OpenResidual", "ClosedResidual", "ExactClass", "OracleNeeded"):
        return "PASS_TO_MASTER"
    return "OPEN_RESIDUAL"


def run_swarm(packet: Dict[str, Any]) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    """Run fixture retinue; returns final packet and transcript."""
    transcript: List[Dict[str, Any]] = []
    hy = hella_hygiene(packet)
    transcript.append({"act": "hella", "issues": hy})
    if hy:
        packet = deepcopy(packet)
        packet["terminal"] = {"kind": "Refusal", "notes": "hella: " + str(hy)}
        packet.setdefault("swarm", {})["woland_verdict"] = "REFUSE"
        return packet, transcript

    draft = begemot_generate(packet)
    transcript.append({"act": "begemot", "round": 0, "event": "generate"})
    verdict = "CONTINUE"
    for r in range(1, MAX_ROUNDS + 1):
        findings = koroviev_critique(draft)
        transcript.append({"act": "koroviev", "round": r, "findings": findings})
        verdict = woland_decide(draft, findings, r)
        transcript.append({"act": "woland", "round": r, "verdict": verdict})
        if verdict != "CONTINUE":
            break
        draft = begemot_generate(draft, findings)
        transcript.append({"act": "begemot", "round": r, "event": "repair"})

    draft = deepcopy(draft)
    swarm = draft.setdefault("swarm", {})
    swarm["rounds"] = len([t for t in transcript if t.get("act") == "koroviev"])
    if verdict == "CONTINUE":
        verdict = "OPEN_RESIDUAL"
    swarm["woland_verdict"] = verdict
    if verdict == "PASS_TO_MASTER":
        transcript.append(
            {
                "act": "master",
                "event": "schedule_sandbox_only",
                "lean": "PENDING_TARGETS",
            }
        )
    draft["authority_effect"] = "None"
    return draft, transcript


def load_example(name: str) -> Dict[str, Any]:
    here = Path(__file__).resolve()
    root = here.parents[2]
    path = (
        root
        / "omega_engine/research/omega_engine_theory_wip"
        / f"07_algorithm_prime_000_{name}"
    )
    return json.loads(path.read_text(encoding="utf-8"))


def main() -> None:
    for name in ("example_mub_wall_v0.json", "example_fsp_channel_a_v0.json"):
        pkt = load_example(name)
        final, tr = run_swarm(pkt)
        print("===", name, "===")
        print("verdict", final.get("swarm", {}).get("woland_verdict"))
        print("terminal", final.get("terminal"))
        print("rounds", final.get("swarm", {}).get("rounds"))
        print("transcript_steps", len(tr))


if __name__ == "__main__":
    main()
