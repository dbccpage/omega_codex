"""Operad operation inventory and type registry loader with SETTLED/PROPOSED drift detection.

Supports stdlib JSON unconditionally and optional PyYAML when installed.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Any

from .colours import (
    AUTHORITY_EFFECT_NONE,
    CANONICAL_COLOURS,
    Colour,
    Ok,
    Polarity,
    Refusal,
    RefusalCode,
    ResidualEffect,
    Result,
    Terms,
    canonical_json,
    make_exact_fraction,
)
from .planar import MAX_OP_COST, OperadOp
from .polarized import AntiOpGuard, GraftSite, PolarizedOperad, SomaticWeight
from .slices import SwarmWing


class RegistryStatus(str, Enum):
    """Canon lifecycle status of an inventory or type-registry family."""

    SETTLED = "SETTLED"
    PROPOSED = "PROPOSED"


@dataclass(frozen=True)
class DriftReport:
    """Comparison of an inventory's declared vocabulary against canonical C_10 and enums."""

    status: RegistryStatus
    unknown_colours: tuple[str, ...]
    missing_canonical_colours: tuple[str, ...]
    proposed_fields: tuple[str, ...]
    is_clean: bool
    authority_effect: str = AUTHORITY_EFFECT_NONE


@dataclass(frozen=True)
class LoadedInventory:
    """Validated operad inventory bound to its content-addressed SHA-256 digest."""

    schema_version: str
    status: RegistryStatus
    operad: PolarizedOperad
    inventory_digest: str
    drift: DriftReport
    authority_effect: str = AUTHORITY_EFFECT_NONE


def parse_inventory_dict(data: object) -> Result[LoadedInventory]:
    """Validate an operad inventory mapping into a PolarizedOperad with drift report."""
    if not isinstance(data, dict):
        return Refusal(
            code=RefusalCode.INVENTORY_DRIFT,
            message="Inventory root must be a JSON/YAML object",
        )

    authority = data.get("authority_effect", AUTHORITY_EFFECT_NONE)
    if authority != AUTHORITY_EFFECT_NONE:
        return Refusal(
            code=RefusalCode.AUTHORITY_VIOLATION,
            message=f"Inventory authority_effect must be 'None', got {authority!r}",
        )

    schema_version = data.get("schema_version", "pfp.operads.inventory.v0")
    if type(schema_version) is not str or not schema_version.strip():
        return Refusal(
            code=RefusalCode.INVENTORY_DRIFT,
            message="schema_version must be a non-empty str",
        )

    raw_status = data.get("status", RegistryStatus.SETTLED.value)
    if raw_status == RegistryStatus.SETTLED.value:
        status = RegistryStatus.SETTLED
    elif raw_status == RegistryStatus.PROPOSED.value:
        status = RegistryStatus.PROPOSED
    else:
        return Refusal(
            code=RefusalCode.INVENTORY_DRIFT,
            message=f"Inventory status must be SETTLED or PROPOSED, got {raw_status!r}",
        )

    declared_colours = data.get("colours", list(CANONICAL_COLOURS))
    if not isinstance(declared_colours, list) or not all(type(c) is str for c in declared_colours):
        return Refusal(
            code=RefusalCode.INVALID_COLOUR,
            message="colours must be a list of canonical colour strings",
        )
    unknown_colours = tuple(sorted(set(declared_colours) - set(CANONICAL_COLOURS)))
    missing_canonical = tuple(sorted(set(CANONICAL_COLOURS) - set(declared_colours)))
    if unknown_colours:
        return Refusal(
            code=RefusalCode.INVALID_COLOUR,
            message=f"Inventory declares colours outside closed C_10: {list(unknown_colours)}",
            detail={"unknown_colours": list(unknown_colours)},
        )

    raw_ops = data.get("ops", [])
    if not isinstance(raw_ops, list):
        return Refusal(
            code=RefusalCode.INVENTORY_DRIFT,
            message="ops must be a list",
        )

    operad = PolarizedOperad()
    proposed_fields: list[str] = []
    if status is RegistryStatus.PROPOSED:
        proposed_fields.append("inventory.status=PROPOSED")

    for entry in raw_ops:
        if not isinstance(entry, dict):
            return Refusal(RefusalCode.INVENTORY_DRIFT, "Each op entry must be an object")
        op_id = entry.get("op_id")
        if type(op_id) is not str or not op_id.strip():
            return Refusal(RefusalCode.INVENTORY_DRIFT, "op_id must be a non-empty str")

        raw_inputs = entry.get("inputs")
        if not isinstance(raw_inputs, list):
            return Refusal(RefusalCode.INVALID_COLOUR, f"Op {op_id!r} inputs must be a list")
        parsed_inputs: list[Colour] = []
        for raw_c in raw_inputs:
            c_res = Colour.parse(raw_c)
            if c_res.is_refusal:
                return c_res
            parsed_inputs.append(c_res.value)

        out_res = Colour.parse(entry.get("output"))
        if out_res.is_refusal:
            return out_res

        pol_res = Polarity.parse(entry.get("polarity", Polarity.PLUS.value))
        if pol_res.is_refusal:
            return pol_res

        eff_res = ResidualEffect.parse(entry.get("residual_effect", ResidualEffect.UNKNOWN.value))
        if eff_res.is_refusal:
            return eff_res
        if eff_res.value is not ResidualEffect.UNKNOWN and entry.get("status") == "PROPOSED":
            proposed_fields.append(f"op:{op_id}:residual_effect")

        wing_res = SwarmWing.parse(entry.get("capability_slice", SwarmWing.TECHNE.value))
        if wing_res.is_refusal:
            return wing_res

        raw_terms = entry.get("terms", [])
        if not isinstance(raw_terms, list) or not all(type(t) is str for t in raw_terms):
            return Refusal(RefusalCode.INVENTORY_DRIFT, f"Op {op_id!r} terms must be a list of str")

        is_id = entry.get("is_identity", False)
        if type(is_id) is not bool:
            return Refusal(RefusalCode.INVALID_IDENTITY, f"Op {op_id!r} is_identity must be bool")

        cost = entry.get("cost", 0 if is_id else 1)
        if type(cost) is not int or cost < 0 or cost > MAX_OP_COST:
            return Refusal(
                RefusalCode.INVALID_RATIONAL,
                f"Op {op_id!r} cost must be int in 0..={MAX_OP_COST}",
            )

        try:
            op = OperadOp(
                op_id=op_id,
                inputs=tuple(parsed_inputs),
                output=out_res.value,
                polarity=pol_res.value,
                residual_effect=eff_res.value,
                capability_slice=wing_res.value.value,
                terms=Terms(holds_on=tuple(raw_terms)),
                is_identity=is_id,
                cost=cost,
            )
        except (TypeError, ValueError) as exc:
            return Refusal(RefusalCode.INVALID_IDENTITY, str(exc))

        reg = operad.register_op(op)
        if reg.is_refusal:
            return reg

    raw_anti = data.get("anti_ops", [])
    if not isinstance(raw_anti, list):
        return Refusal(RefusalCode.INVENTORY_DRIFT, "anti_ops must be a list")

    for entry in raw_anti:
        if not isinstance(entry, dict):
            return Refusal(RefusalCode.INVENTORY_DRIFT, "Each anti_op entry must be an object")
        anti_id = entry.get("anti_op_id")
        target_id = entry.get("target_op_id")
        slot = entry.get("slot")
        if type(anti_id) is not str or not anti_id.strip():
            return Refusal(RefusalCode.GUARD_SLOT_INVALID, "anti_op_id must be non-empty str")
        if type(target_id) is not str or not target_id.strip():
            return Refusal(RefusalCode.GUARD_SLOT_INVALID, "target_op_id must be non-empty str")
        if type(slot) is not int or slot < 0:
            return Refusal(RefusalCode.GUARD_SLOT_INVALID, f"Anti-op {anti_id!r} slot invalid")

        insp_res = Colour.parse(entry.get("inspects"))
        if insp_res.is_refusal:
            return insp_res

        raw_refusal = entry.get("refusal_code", RefusalCode.POLARITY_BLOCKED.value)
        try:
            refusal_code = RefusalCode(raw_refusal)
        except ValueError:
            return Refusal(
                RefusalCode.INVENTORY_DRIFT,
                f"Anti-op {anti_id!r} uses unknown refusal_code {raw_refusal!r}",
            )

        raw_site = entry.get("graft_site", GraftSite.VERTEX.value)
        try:
            graft_site = GraftSite(raw_site)
        except ValueError:
            return Refusal(
                RefusalCode.INVENTORY_DRIFT,
                f"Anti-op {anti_id!r} uses unknown graft_site {raw_site!r}",
            )

        w_num = entry.get("weight_num", 1)
        w_den = entry.get("weight_den", 1)
        w_res = make_exact_fraction(w_num, w_den, allow_negative=False)
        if w_res.is_refusal:
            return w_res

        d_num = entry.get("decay_num", 1)
        d_den = entry.get("decay_den", 2)
        if type(d_num) is not int or type(d_den) is not int or d_den <= 0 or d_num <= 0 or d_num > d_den:
            return Refusal(
                RefusalCode.INVALID_RATIONAL,
                f"Anti-op {anti_id!r} has invalid rational decay {d_num}/{d_den}",
            )

        guard = AntiOpGuard(
            anti_op_id=anti_id,
            target_op_id=target_id,
            slot=slot,
            inspects=insp_res.value,
            refusal_code=refusal_code,
            graft_site=graft_site,
            somatic_weight=SomaticWeight(weight=w_res.value, decay_num=d_num, decay_den=d_den),
            summary=str(entry.get("summary", "")),
        )
        reg_guard = operad.register_anti_op(guard)
        if reg_guard.is_refusal:
            return reg_guard

    inv_digest = hashlib.sha256(canonical_json(data).encode("utf-8")).hexdigest()
    drift = DriftReport(
        status=status,
        unknown_colours=unknown_colours,
        missing_canonical_colours=missing_canonical,
        proposed_fields=tuple(sorted(set(proposed_fields))),
        is_clean=(status is RegistryStatus.SETTLED and not unknown_colours and not missing_canonical),
        authority_effect=AUTHORITY_EFFECT_NONE,
    )
    return Ok(
        LoadedInventory(
            schema_version=schema_version,
            status=status,
            operad=operad,
            inventory_digest=inv_digest,
            drift=drift,
            authority_effect=AUTHORITY_EFFECT_NONE,
        )
    )


def load_inventory_file(path: str | Path) -> Result[LoadedInventory]:
    """Load an inventory from JSON (stdlib) or YAML (optional PyYAML)."""
    file_path = Path(path)
    if not file_path.is_file():
        return Refusal(
            code=RefusalCode.INVENTORY_DRIFT,
            message=f"Inventory file not found: {file_path}",
        )
    text = file_path.read_text(encoding="utf-8")
    suffix = file_path.suffix.lower()
    if suffix in (".yaml", ".yml"):
        try:
            import yaml  # type: ignore[import-untyped]
        except ImportError:
            return Refusal(
                code=RefusalCode.INVENTORY_DRIFT,
                message="PyYAML is not installed; provide JSON inventory or install PyYAML",
            )
        try:
            parsed = yaml.safe_load(text)
        except Exception as exc:
            return Refusal(RefusalCode.INVENTORY_DRIFT, f"YAML parse error: {exc}")
    else:
        try:
            parsed = json.loads(text)
        except json.JSONDecodeError as exc:
            return Refusal(RefusalCode.INVENTORY_DRIFT, f"JSON parse error: {exc}")
    return parse_inventory_dict(parsed)
