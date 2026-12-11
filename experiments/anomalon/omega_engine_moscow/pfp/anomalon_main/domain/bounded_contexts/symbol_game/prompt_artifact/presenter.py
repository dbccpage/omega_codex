"""Presenter, rendering, and parsing functions for PromptArtifact and EliminationReceipt.

AuthorityEffect: None.
"""

from __future__ import annotations

import re
from typing import Sequence

from omega_engine_pfp.domain.shared_kernel import DEFAULT_REQUIRED_FIELDS
from omega_engine_pfp.domain.validation import _fail, normalize_utf8_lf

from .entity import EliminationReceiptV1
from .value_objects import (
    DemandItemV1,
    ObjectiveTypedV1,
    ObstructionHintV1,
)


def render_prompt_body(
    regime_bytes: bytes,
    *,
    objective_typed: ObjectiveTypedV1,
    admitted_constructors: Sequence[str] = (),
    open_obstructions: Sequence[ObstructionHintV1] = (),
    demand_set: Sequence[DemandItemV1] = (),
    kill_conditions: Sequence[str] = (),
    required_reply_fields: Sequence[str] = (),
) -> bytes:
    """Deterministically render canonical prompt body UTF-8 LF bytes."""
    regime_text = normalize_utf8_lf(regime_bytes).decode("utf-8").strip()

    ctors_lines = "\n".join(f"- {c}" for c in sorted(set(admitted_constructors))) or "none"

    sorted_obs = sorted(open_obstructions, key=lambda x: str(x.obstruction_id))
    obs_lines = (
        "\n".join(
            f"- {o.obstruction_id} [{o.family}] ({o.residual_colour.value})"
            + (f" mag={o.magnitude}" if o.magnitude is not None else "")
            + (f" demand={o.demand_id}" if o.demand_id is not None else "")
            for o in sorted_obs
        )
        or "none"
    )

    sorted_dem = sorted(demand_set, key=lambda x: str(x.demand_id))
    dem_lines = (
        "\n".join(
            f"- {d.demand_id} [{d.kind}]" + (f": {d.note}" if getattr(d, "note", None) else "")
            for d in sorted_dem
        )
        or "none"
    )

    kills_lines = "\n".join(f"- {k}" for k in sorted(set(kill_conditions))) or "none"

    target_obs = ",".join(sorted(set(str(x) for x in objective_typed.target_obstruction_ids))) or "none"
    target_dem = ",".join(sorted(set(str(x) for x in objective_typed.target_demand_ids))) or "none"
    reply_fields = ",".join(sorted(set(required_reply_fields))) or ",".join(
        sorted(set(DEFAULT_REQUIRED_FIELDS))
    )

    rendered = (
        f"{regime_text}\n\n"
        f"=== STRUCTURED OBJECTIVE ===\n"
        f"KIND: {objective_typed.kind}\n"
        f"SUMMARY: {objective_typed.summary}\n"
        f"TARGET_OBSTRUCTIONS: {target_obs}\n"
        f"TARGET_DEMANDS: {target_dem}\n\n"
        f"=== ADMITTED CONSTRUCTORS ===\n"
        f"{ctors_lines}\n\n"
        f"=== OPEN OBSTRUCTIONS ===\n"
        f"{obs_lines}\n\n"
        f"=== DEMAND SET ===\n"
        f"{dem_lines}\n\n"
        f"=== ACTIVE KILL CONDITIONS ===\n"
        f"{kills_lines}\n\n"
        f"=== REQUIRED REPLY FIELDS ===\n"
        f"{reply_fields}\n"
    )
    return rendered.encode("utf-8")


def render_elimination_receipt_block(receipt: EliminationReceiptV1) -> str:
    """Render the machine elimination receipt block appended after host verify."""
    elim_str = ", ".join(receipt.eliminated_obstruction_ids) if receipt.eliminated_obstruction_ids else "none"
    dual_str = receipt.dual_witness_ref if receipt.dual_witness_ref is not None else "null"
    return (
        "```elimination_receipt\n"
        f"ELIMINATED: {elim_str}\n"
        f"PRIOR_RESIDUAL_COLOUR: {receipt.prior_residual_colour}\n"
        f"NEW_RESIDUAL_COLOUR: {receipt.new_residual_colour}\n"
        f"EVIDENCE_ROOT: {receipt.evidence_root}\n"
        f"DUAL_WITNESS_REF: {dual_str}\n"
        f"AUTHORITY_EFFECT: {receipt.authority_effect}\n"
        "```\n"
    )


def parse_elimination_receipt_block(text: str) -> dict[str, str] | None:
    """Parse elimination receipt block fields if present in text."""
    pattern = re.compile(r"```elimination_receipt\s*\n(.*?)```", re.DOTALL)
    match = pattern.search(text)
    if match is None:
        return None
    block_text = match.group(1)
    fields: dict[str, str] = {}
    field_pattern = re.compile(r"^([A-Z_]+):\s*(.*)$", re.MULTILINE)
    for fm in field_pattern.finditer(block_text):
        key = fm.group(1).strip()
        value = fm.group(2).strip()
        if key in fields:
            _fail(f"duplicate elimination receipt field: {key}")
        fields[key] = value
    return fields


__all__ = [
    "parse_elimination_receipt_block",
    "render_elimination_receipt_block",
    "render_prompt_body",
]
