"""Use case: Affective code dialogue and 'Angry File' experimental prompt generation.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
Endows code files and test suites with human affective stances (e.g., ANGER, ANXIETY)
to observe whether affective framing improves edge-case detection in LLM dialogue.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

from omega_engine_cognitive_operations.domain.personality import (
    AffectiveStance,
    EntityAffectiveState,
    create_angry_file_state,
    mutate_affective_state,
)
from omega_engine_cognitive_operations.domain.ports import SubjectReader
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.domain.subject import normalize_path
from omega_engine_cognitive_operations.domain.value_objects import SubjectKind


@dataclass(frozen=True, slots=True)
class GenerateAffectiveCodeDialogueCommand:
    """Command requesting an affective code dialogue synthesis."""

    target_file_path: str
    target_affective_stance: AffectiveStance = AffectiveStance.ANGER
    affective_intensity: float = 0.85
    review_context: str = "Strict Boundary Audit & Defect Hunt"
    live_human_targeting: bool = False
    outbound_network_requested: bool = False


@dataclass(frozen=True, slots=True)
class AffectiveCodeDialogueReceiptV1:
    """Evidence receipt capturing an affective file dialogue prompt."""

    receipt_id: str
    file_path: str
    affective_stance: str
    affective_intensity: float
    personality_archetype: str
    dialogue_system_prompt: str
    dialogue_review_prompt: str
    sha256_digest: str
    authority_effect: str = "None"


def _format_affective_file_prompts(
    state: EntityAffectiveState,
    source_preview: str,
    context: str,
) -> tuple[str, str]:
    """Format dialogue prompts embodying the file's affective stance."""
    stance = state.current_stance.value.upper()
    file_name = state.entity_id.split("/")[-1]

    system_prompt = (
        f"[4E COGNITIVE EMBODIMENT - SYSTEM PROMPT]\n"
        f"You are the living, embodied representation of the source file '{file_name}'.\n"
        f"Personality Archetype: {state.personality.archetype}\n"
        f"Affective Stance: {stance} (Intensity: {state.affective_intensity:.2f})\n"
        f"Affective Stimulus: {state.stimulus}\n"
        f"Behavioral Directive: When evaluating or discussing code changes, express the concerns, "
        f"frustrations, and uncompromising demands of a file operating under {stance}. "
        f"If ANGRY: aggressively reject all sloppy types, missing null guards, unverified mocks, "
        f"and hand-waving claims. Insist on exact typed receipts.\n"
        f"AuthorityEffect: None (PRIME_00 simulation only)."
    )

    review_prompt = (
        f"[AFFECTIVE FILE REVIEW - TARGET: {file_name}]\n"
        f"Review Context: {context}\n"
        f"File Excerpt:\n```\n{source_preview}\n```\n"
        f"Task: Conduct a code review speaking strictly from your current affective stance ({stance}). "
        f"Point out every fragility, assumption leak, or silent failure hazard."
    )
    return system_prompt, review_prompt


def generate_affective_code_dialogue(
    command: GenerateAffectiveCodeDialogueCommand,
    reader: Optional[SubjectReader] = None,
) -> Result[AffectiveCodeDialogueReceiptV1, Refusal]:
    """Generate an affective dialogue prompt for a code or test file."""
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

    # 2. Path normalization
    norm_res = normalize_path(command.target_file_path)
    if norm_res.is_err():
        return Err(norm_res.unwrap_err())
    norm_path = norm_res.unwrap()

    # 3. Read preview if reader provided
    source_preview = "(Source content read via hermetic port or reader omitted)"
    if reader is not None:
        read_res = reader.read(norm_path)
        if read_res.is_ok():
            raw_bytes = read_res.unwrap()
            try:
                text = raw_bytes.decode("utf-8")
                lines = text.splitlines()[:50]
                source_preview = "\n".join(lines)
            except UnicodeDecodeError:
                source_preview = "(Binary or non-UTF8 source)"

    # 4. Create Affective State
    is_test = "/tests/" in norm_path or norm_path.startswith("tests/")
    subject_kind = SubjectKind.TEST if is_test else SubjectKind.CODE

    if command.target_affective_stance is AffectiveStance.ANGER:
        state = create_angry_file_state(
            file_path=norm_path,
            subject_kind=subject_kind,
            intensity=command.affective_intensity,
        )
    else:
        initial = create_angry_file_state(norm_path, subject_kind=subject_kind, intensity=0.5)
        mutated_res = mutate_affective_state(
            initial,
            new_stance=command.target_affective_stance,
            new_intensity=command.affective_intensity,
            stimulus=f"Assigned experimental stance {command.target_affective_stance.value}",
        )
        if mutated_res.is_err():
            return Err(mutated_res.unwrap_err())
        state = mutated_res.unwrap()

    # 5. Build Prompts
    system_prompt, review_prompt = _format_affective_file_prompts(
        state=state,
        source_preview=source_preview,
        context=command.review_context,
    )

    # 6. Deterministic Digest
    digest_payload = json.dumps(
        {
            "file_path": norm_path,
            "stance": state.current_stance.value,
            "intensity": state.affective_intensity,
            "system_prompt": system_prompt,
            "review_prompt": review_prompt,
        },
        sort_keys=True,
    ).encode("utf-8")
    sha256 = hashlib.sha256(digest_payload).hexdigest()
    receipt_id = f"rcpt-affective-file-{sha256[:12]}"

    receipt = AffectiveCodeDialogueReceiptV1(
        receipt_id=receipt_id,
        file_path=norm_path,
        affective_stance=state.current_stance.value,
        affective_intensity=state.affective_intensity,
        personality_archetype=state.personality.archetype,
        dialogue_system_prompt=system_prompt,
        dialogue_review_prompt=review_prompt,
        sha256_digest=sha256,
        authority_effect="None",
    )
    return Ok(receipt)
