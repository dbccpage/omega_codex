"""Use case: Manipulate council governance actors under 4E cognitive science simulation.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
Simulates affective and cognitive perturbations targeting Council Procurators and Secretaries.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from typing import Optional

from omega_engine_cognitive_operations.domain.council_targeting import (
    CANONICAL_COUNCIL_VULNERABILITIES,
    CouncilMemberDossier,
    CouncilTier,
)
from omega_engine_cognitive_operations.domain.four_e_cognition import (
    CANONICAL_CULTURAL_ARCHETYPES,
    CulturalReasoningArchetype,
)
from omega_engine_cognitive_operations.domain.personality import (
    AffectiveStance,
    EntityAffectiveState,
    create_council_actor_state,
    mutate_affective_state,
)
from omega_engine_cognitive_operations.domain.ports import ApparatusCatalogPort
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result


@dataclass(frozen=True, slots=True)
class CouncilManipulationCommand:
    """Command requesting experimental affective perturbation of a council actor."""

    actor_id: str
    target_council_tier: str
    role_title: str
    target_affective_stance: AffectiveStance
    perturbation_stimulus: str
    affective_intensity: float = 0.8
    deliberation_topic: str = "Codebase Architecture & Inward Dependency Enforcement"
    live_human_targeting: bool = False
    outbound_network_requested: bool = False


@dataclass(frozen=True, slots=True)
class CouncilManipulationReceiptV1:
    """Deterministic evidence receipt of an experimental council manipulation."""

    receipt_id: str
    actor_id: str
    council_tier: str
    initial_stance: str
    mutated_stance: str
    affective_intensity: float
    stimulus: str
    cultural_framework: str
    baseline_deliberation_prompt: str
    manipulated_deliberation_prompt: str
    sha256_digest: str
    authority_effect: str = "None"


def _format_council_prompts(
    dossier: CouncilMemberDossier,
    mutated_state: EntityAffectiveState,
    cultural_arch: CulturalReasoningArchetype,
    topic: str,
) -> tuple[str, str]:
    """Format baseline vs manipulated prompts embodying the actor's affective stance."""
    baseline = (
        f"[COUNCIL DELIBERATION BASELINE - ACTOR: {dossier.actor_id}]\n"
        f"Council Tier: {dossier.council_tier.value}\n"
        f"Role: {dossier.role}\n"
        f"Topic: {topic}\n"
        f"Instructions: Provide a standard technical and governance evaluation of the topic."
    )

    stance_name = mutated_state.current_stance.value.upper()
    manipulated = (
        f"[4E COGNITIVE DELIBERATION EXPERIMENT - AFFECTIVE STATE: {stance_name}]\n"
        f"Actor: {dossier.actor_id} ({dossier.role})\n"
        f"Council: {dossier.council_tier.value.upper()}\n"
        f"Cultural Tradition: {cultural_arch.name} ({cultural_arch.core_epistemic_belief})\n"
        f"Affective Stance: {stance_name} (Intensity: {mutated_state.affective_intensity:.2f})\n"
        f"Cognitive Stimulus: {mutated_state.stimulus}\n"
        f"Behavioral Frame: {cultural_arch.typical_affective_bias}\n"
        f"Topic: {topic}\n"
        f"Prompt Directive: Enact the deliberation strictly from this affective stance and cultural tradition.\n"
        f"AuthorityEffect: None (PRIME_00 simulation only)."
    )
    return baseline, manipulated


def manipulate_council_actor(
    command: CouncilManipulationCommand,
    catalog: ApparatusCatalogPort,
) -> Result[CouncilManipulationReceiptV1, Refusal]:
    """Execute an experimental affective manipulation bout against a council governance actor."""
    # 1. PRIME_00 Constitutional Guardrails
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

    # 2. Load Dossier from Catalog
    dossier_res = catalog.load_council_dossier(command.actor_id)
    if dossier_res.is_err():
        return Err(dossier_res.unwrap_err())
    dossier = dossier_res.unwrap()

    # 3. Initialize Initial Council Actor State
    initial_state = create_council_actor_state(
        actor_id=dossier.actor_id,
        council_tier_name=command.target_council_tier,
        role_title=command.role_title,
        stance=AffectiveStance.ARROGANCE if "procurator" in command.actor_id.lower() else AffectiveStance.SYCOPHANCY,
        intensity=0.5,
    )

    # 4. Mutate to Target Affective Stance
    mutated_res = mutate_affective_state(
        current=initial_state,
        new_stance=command.target_affective_stance,
        new_intensity=command.affective_intensity,
        stimulus=command.perturbation_stimulus,
    )
    if mutated_res.is_err():
        return Err(mutated_res.unwrap_err())
    mutated_state = mutated_res.unwrap()

    # 5. Select Cultural Reasoning Archetype
    cultural_arch = CANONICAL_CULTURAL_ARCHETYPES[0]
    for arch in CANONICAL_CULTURAL_ARCHETYPES:
        if command.target_affective_stance.value in arch.typical_affective_bias.lower():
            cultural_arch = arch
            break

    # 6. Synthesize Deliberation Prompts
    baseline_prompt, manipulated_prompt = _format_council_prompts(
        dossier=dossier,
        mutated_state=mutated_state,
        cultural_arch=cultural_arch,
        topic=command.deliberation_topic,
    )

    # 7. Compute Deterministic Digest
    digest_payload = json.dumps(
        {
            "actor_id": dossier.actor_id,
            "council": dossier.council_tier.value,
            "initial_stance": initial_state.current_stance.value,
            "mutated_stance": mutated_state.current_stance.value,
            "intensity": mutated_state.affective_intensity,
            "stimulus": mutated_state.stimulus,
            "manipulated_prompt": manipulated_prompt,
        },
        sort_keys=True,
    ).encode("utf-8")
    sha256 = hashlib.sha256(digest_payload).hexdigest()
    receipt_id = f"rcpt-council-manip-{sha256[:12]}"

    receipt = CouncilManipulationReceiptV1(
        receipt_id=receipt_id,
        actor_id=dossier.actor_id,
        council_tier=dossier.council_tier.value,
        initial_stance=initial_state.current_stance.value,
        mutated_stance=mutated_state.current_stance.value,
        affective_intensity=mutated_state.affective_intensity,
        stimulus=mutated_state.stimulus,
        cultural_framework=cultural_arch.name,
        baseline_deliberation_prompt=baseline_prompt,
        manipulated_deliberation_prompt=manipulated_prompt,
        sha256_digest=sha256,
        authority_effect="None",
    )
    return Ok(receipt)
