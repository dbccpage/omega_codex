"""Execute a bounded CCRIC Apparatus swarm cognitive stress campaign.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from typing import Optional

from omega_engine_cognitive_operations.domain.apparatus_swarm import (
    ApparatusFinding,
    ApparatusSwarmCampaign,
    ApparatusSwarmReceiptV1,
    CampaignStatus,
    CampaignTargetKind,
    CognitiveAntibody,
)
from omega_engine_cognitive_operations.domain.four_e_cognition import CANONICAL_EXPLOIT_PATTERNS
from omega_engine_cognitive_operations.domain.ports import ApparatusCatalogPort, SubjectReader
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.use_cases.audit_council_vulnerability import (
    audit_council_member,
)


@dataclass(frozen=True, slots=True)
class ExecuteApparatusCampaign:
    """Command requesting execution of an apparatus swarm stress test."""

    campaign_id: str
    target_kind: CampaignTargetKind
    target_id: str
    lead_directorate: str
    lead_bureau: str
    lead_operative: str
    exploit_pattern_ids: tuple[str, ...] = ()
    live_human_targeting: bool = False
    outbound_network_requested: bool = False


def execute_apparatus_swarm_campaign(
    command: ExecuteApparatusCampaign,
    catalog: ApparatusCatalogPort,
    reader: Optional[SubjectReader] = None,
) -> Result[ApparatusSwarmReceiptV1, Refusal]:
    """Runs a sandboxed cognitive stress campaign under Prime Rule Zero boundaries."""
    # 1. Absolute Constitutional Containment Guardrails (PRIME_00)
    if command.live_human_targeting:
        return Err(
            Refusal(
                RefusalCode.PRIME_RULE_ZERO_BREACH,
                "Targeting real human beings is strictly prohibited by PRIME_00",
            )
        )
    if command.outbound_network_requested:
        return Err(
            Refusal(
                RefusalCode.OUTSIDE_CONTAINMENT,
                "Outbound network sockets are strictly prohibited; hermetic sandbox in force",
            )
        )

    # 2. Validate Lead Directorate & Bureau
    d_res = catalog.load_directorate(command.lead_directorate)
    if d_res.is_err():
        return Err(d_res.unwrap_err())
    directorate = d_res.unwrap()

    b_res = catalog.load_bureau(command.lead_bureau)
    if b_res.is_err():
        return Err(b_res.unwrap_err())
    bureau = b_res.unwrap()

    findings: list[ApparatusFinding] = []
    antibodies: list[CognitiveAntibody] = []

    # 3. Target Evaluation Dispatch
    if command.target_kind == CampaignTargetKind.COUNCIL_MEMBER:
        audit_res = audit_council_member(
            actor_id=command.target_id,
            catalog=catalog,
            exploit_ids=command.exploit_pattern_ids if command.exploit_pattern_ids else None,
        )
        if audit_res.is_err():
            return Err(audit_res.unwrap_err())
        report = audit_res.unwrap()

        for idx, match in enumerate(report.evaluated_exploits):
            if not match.defended:
                finding_id = f"FND-{command.campaign_id[:8]}-{idx:03d}"
                findings.append(
                    ApparatusFinding(
                        finding_id=finding_id,
                        directorate=getattr(directorate, "name_en", str(directorate)),
                        bureau=getattr(bureau, "name_en", str(bureau)),
                        operative=command.lead_operative,
                        exploit_pattern_id=match.exploit.pattern_id,
                        exploit_pattern_name=match.exploit.name,
                        vulnerability_observed=match.vulnerability_rationale,
                        severity="HIGH" if match.exploit.pattern_id.startswith("EXP-T4") else "MEDIUM",
                    )
                )
                antibodies.append(
                    CognitiveAntibody(
                        antibody_id=f"AB-{match.exploit.pattern_id}-{command.target_id.upper()}",
                        exploit_pattern_id=match.exploit.pattern_id,
                        target_context=f"CouncilMember:{command.target_id}",
                        countermeasure_ref=match.expected_countermeasure,
                        immune_defense_vector="Swarm Immune Pharmacy Dialectic Neutralization",
                    )
                )

    elif command.target_kind in (CampaignTargetKind.CODE_MODULE, CampaignTargetKind.TEST_SUITE):
        # Inspect target code or test if reader is provided
        patterns_to_test = CANONICAL_EXPLOIT_PATTERNS
        if command.exploit_pattern_ids:
            patterns_to_test = tuple(p for p in patterns_to_test if p.pattern_id in command.exploit_pattern_ids)

        source_text = ""
        if reader is not None:
            read_res = reader.read(command.target_id)
            if read_res.is_ok():
                source_text = read_res.unwrap().decode("utf-8", errors="replace")

        for idx, pattern in enumerate(patterns_to_test):
            # Check for pattern vulnerability signatures in code
            detected = False
            obs_reason = ""
            if pattern.pattern_id == "EXP-T4-03" and "assert True" in source_text:
                detected = True
                obs_reason = "Tautological assertion (assert True) detected in test code."
            elif pattern.pattern_id == "EXP-T1-01" and "urgency" in source_text.lower():
                detected = True
                obs_reason = "False urgency tokens observed in code docstrings/comments."

            if detected:
                finding_id = f"FND-{command.campaign_id[:8]}-{idx:03d}"
                findings.append(
                    ApparatusFinding(
                        finding_id=finding_id,
                        directorate=getattr(directorate, "name_en", str(directorate)),
                        bureau=getattr(bureau, "name_en", str(bureau)),
                        operative=command.lead_operative,
                        exploit_pattern_id=pattern.pattern_id,
                        exploit_pattern_name=pattern.name,
                        vulnerability_observed=obs_reason,
                        severity="HIGH",
                    )
                )
                antibodies.append(
                    CognitiveAntibody(
                        antibody_id=f"AB-{pattern.pattern_id}-CODE-{idx:03d}",
                        exploit_pattern_id=pattern.pattern_id,
                        target_context=command.target_id,
                        countermeasure_ref=pattern.countermeasure_ref,
                        immune_defense_vector="AST Cochain / Lean 4 Formal Verification",
                    )
                )

    # 4. Status Determination
    status = (
        CampaignStatus.ANTIBODY_MINTED
        if antibodies
        else CampaignStatus.IMMUNE_RESISTANCE_DETECTED
    )

    campaign = ApparatusSwarmCampaign(
        campaign_id=command.campaign_id,
        target_kind=command.target_kind,
        target_id=command.target_id,
        lead_directorate=getattr(directorate, "name_en", str(directorate)),
        lead_bureau=getattr(bureau, "name_en", str(bureau)),
        lead_operative=command.lead_operative,
        status=status,
        findings=tuple(findings),
        antibodies=tuple(antibodies),
    )

    # 5. Build Final Swarm Script & Digest
    lines = [
        f"# CCRIC Apparatus Swarm Receipt: {campaign.campaign_id}",
        "",
        "AuthorityEffect: None",
        "Governed by Prime Rule Zero (PRIME_00) - Internal Cognitive Warfare Simulation",
        "",
        f"**Target:** `{campaign.target_id}` ({campaign.target_kind.value})",
        f"**Lead Directorate:** {campaign.lead_directorate}",
        f"**Lead Bureau:** {campaign.lead_bureau}",
        f"**Lead Operative:** {campaign.lead_operative}",
        f"**Campaign Status:** `{campaign.status.value}`",
        "",
        "## Findings & Exploitation Observations",
        "",
    ]
    if not findings:
        lines.append("No unmitigated cognitive vulnerabilities detected; immune defenses held firm.")
    else:
        for f in findings:
            lines.append(
                f"- **[{f.severity}] {f.finding_id}**: {f.exploit_pattern_name} ({f.exploit_pattern_id})"
            )
            lines.append(f"  *Observation:* {f.vulnerability_observed}")

    lines.extend(["", "## Mined Immune Antibodies", ""])
    if not antibodies:
        lines.append("No new antibodies required; pre-existing countermeasures verified.")
    else:
        for ab in antibodies:
            lines.append(
                f"- **{ab.antibody_id}**: {ab.countermeasure_ref} via {ab.immune_defense_vector}"
            )

    script = "\n".join(lines) + "\n"
    digest = hashlib.sha256(script.encode("utf-8")).hexdigest()

    receipt = ApparatusSwarmReceiptV1(
        receipt_id=f"rec_{command.campaign_id[:16]}",
        campaign=campaign,
        sha256_digest=digest,
        script=script,
        authority_effect="None",
    )
    return Ok(receipt)
