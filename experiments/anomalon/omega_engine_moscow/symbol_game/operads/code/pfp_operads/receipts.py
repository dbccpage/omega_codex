"""Sovereign non-authority DeliberationReceipt with canonical JSON and SHA-256 replay.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
from typing import Any, Sequence

from .colours import (
    AUTHORITY_EFFECT_NONE,
    Colour,
    Ok,
    Refusal,
    RefusalCode,
    Result,
    Terms,
    canonical_json,
)


@dataclass(frozen=True)
class DeliberationReceipt:
    """Content-addressed non-authority receipt bound to inputs, inventory, tree, and terms."""

    receipt_id: str
    op_ids: tuple[str, ...]
    input_colours: tuple[Colour, ...]
    output_colour: Colour
    input_digest: str
    inventory_digest: str
    tree_digest: str
    outcome: str
    refusal_code: RefusalCode | None
    terms: Terms
    authority_effect: str
    canonical_payload: str
    digest_sha256: str

    @classmethod
    def create(
        cls,
        *,
        receipt_id: str,
        op_ids: Sequence[str],
        input_colours: Sequence[Colour],
        output_colour: Colour,
        input_digest: str,
        inventory_digest: str,
        tree_digest: str,
        outcome: str,
        refusal_code: RefusalCode | None = None,
        terms: Terms = Terms(),
        authority_effect: str = AUTHORITY_EFFECT_NONE,
    ) -> Result[DeliberationReceipt]:
        """Construct a checked DeliberationReceipt, refusing any AuthorityEffect != 'None'."""
        if type(authority_effect) is not str or authority_effect != AUTHORITY_EFFECT_NONE:
            return Refusal(
                code=RefusalCode.AUTHORITY_VIOLATION,
                message=(
                    f"DeliberationReceipt requires authority_effect == 'None', "
                    f"got {authority_effect!r}"
                ),
                detail={"authority_effect": str(authority_effect)},
            )
        if type(receipt_id) is not str or not receipt_id.strip():
            return Refusal(
                code=RefusalCode.RECEIPT_TAMPERED,
                message="receipt_id must be a non-empty str",
            )
        if type(outcome) is not str or outcome not in ("OK", "REFUSED"):
            return Refusal(
                code=RefusalCode.RECEIPT_TAMPERED,
                message=f"outcome must be 'OK' or 'REFUSED', got {outcome!r}",
            )
        if outcome == "OK" and refusal_code is not None:
            return Refusal(
                code=RefusalCode.RECEIPT_TAMPERED,
                message="OK receipt cannot carry a refusal_code",
            )
        if outcome == "REFUSED" and not isinstance(refusal_code, RefusalCode):
            return Refusal(
                code=RefusalCode.RECEIPT_TAMPERED,
                message="REFUSED receipt must carry a RefusalCode",
            )
        if not isinstance(output_colour, Colour):
            return Refusal(
                code=RefusalCode.INVALID_COLOUR,
                message="output_colour must be a canonical Colour",
            )
        in_cols = tuple(input_colours)
        for col in in_cols:
            if not isinstance(col, Colour):
                return Refusal(
                    code=RefusalCode.INVALID_COLOUR,
                    message="input_colours must contain canonical Colour values",
                )
        ops_tuple = tuple(op_ids)
        for op_id in ops_tuple:
            if type(op_id) is not str or not op_id.strip():
                return Refusal(
                    code=RefusalCode.RECEIPT_TAMPERED,
                    message="op_ids must contain non-empty str entries",
                )
        if not isinstance(terms, Terms):
            return Refusal(
                code=RefusalCode.AUTHORITY_VIOLATION,
                message="terms must be a Terms instance",
            )

        payload_dict = {
            "authority_effect": AUTHORITY_EFFECT_NONE,
            "input_colours": [c.value for c in in_cols],
            "input_digest": input_digest,
            "inventory_digest": inventory_digest,
            "op_ids": list(ops_tuple),
            "outcome": outcome,
            "output_colour": output_colour.value,
            "receipt_id": receipt_id,
            "refusal_code": refusal_code.value if refusal_code is not None else None,
            "terms": list(terms.holds_on),
            "tree_digest": tree_digest,
        }
        payload_json = canonical_json(payload_dict)
        digest = hashlib.sha256(payload_json.encode("utf-8")).hexdigest()
        return Ok(
            cls(
                receipt_id=receipt_id,
                op_ids=ops_tuple,
                input_colours=in_cols,
                output_colour=output_colour,
                input_digest=input_digest,
                inventory_digest=inventory_digest,
                tree_digest=tree_digest,
                outcome=outcome,
                refusal_code=refusal_code,
                terms=terms,
                authority_effect=AUTHORITY_EFFECT_NONE,
                canonical_payload=payload_json,
                digest_sha256=digest,
            )
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "authority_effect": self.authority_effect,
            "digest_sha256": self.digest_sha256,
            "input_colours": [c.value for c in self.input_colours],
            "input_digest": self.input_digest,
            "inventory_digest": self.inventory_digest,
            "op_ids": list(self.op_ids),
            "outcome": self.outcome,
            "output_colour": self.output_colour.value,
            "receipt_id": self.receipt_id,
            "refusal_code": self.refusal_code.value if self.refusal_code is not None else None,
            "terms": list(self.terms.holds_on),
            "tree_digest": self.tree_digest,
        }


def verify_receipt(receipt: DeliberationReceipt) -> Result[DeliberationReceipt]:
    """Independently recompute canonical JSON and SHA-256 digest to detect tampering."""
    if receipt.authority_effect != AUTHORITY_EFFECT_NONE:
        return Refusal(
            code=RefusalCode.AUTHORITY_VIOLATION,
            message=f"Receipt authority_effect must be 'None', got {receipt.authority_effect!r}",
        )
    rebuilt = DeliberationReceipt.create(
        receipt_id=receipt.receipt_id,
        op_ids=receipt.op_ids,
        input_colours=receipt.input_colours,
        output_colour=receipt.output_colour,
        input_digest=receipt.input_digest,
        inventory_digest=receipt.inventory_digest,
        tree_digest=receipt.tree_digest,
        outcome=receipt.outcome,
        refusal_code=receipt.refusal_code,
        terms=receipt.terms,
        authority_effect=receipt.authority_effect,
    )
    if rebuilt.is_refusal:
        return rebuilt
    expected = rebuilt.value
    if (
        expected.canonical_payload != receipt.canonical_payload
        or expected.digest_sha256 != receipt.digest_sha256
    ):
        return Refusal(
            code=RefusalCode.RECEIPT_TAMPERED,
            message="Receipt canonical payload or SHA-256 digest mismatch on independent replay",
            detail={
                "expected_digest": expected.digest_sha256,
                "got_digest": receipt.digest_sha256,
            },
        )
    return Ok(receipt)


def sha256_canonical(obj: Any) -> str:
    """Compute SHA-256 hex digest of any JSON-serializable object under canonical JSON."""
    return hashlib.sha256(canonical_json(obj).encode("utf-8")).hexdigest()
