"""OEOP Python parity bridge to pfp_operads (OP-18 / C_10 / TermsFacet) and anomalon/operads/contracts.py.

AuthorityEffect: None.
GenesisEffect: None.

Terms:
- holds_on: closed C_10 colours, 8 settled OP-18 subcolours, 5-axis LifecycleFacets with TermsFacet,
  8-letter DdcOp alphabet, exact integer/Fraction thresholds, and ImmuneScreenPort boundaries.
- supplies_terms: deterministic OeopParityReceipt and typed fail-closed refusals (including TWO_SIGNAL_COLLAPSE).
- Receipt: authority_effect stays "None" and authorized_by stays None.

Zero floats, zero ambient network sockets, zero production assert statements.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
from typing import Any, Final

_REPO_ROOT: Final[Path] = Path(__file__).resolve().parents[4]
_PFP_OPERADS_CODE_DIR: Final[Path] = _REPO_ROOT / "experiments" / "pfp" / "operads" / "code"
_CONTRACTS_PATH: Final[Path] = _REPO_ROOT / "experiments" / "anomalon" / "moscow" / "operads" / "contracts.py"

if str(_PFP_OPERADS_CODE_DIR) not in sys.path:
    sys.path.insert(0, str(_PFP_OPERADS_CODE_DIR))


def _load_operads_contracts() -> Any:
    module_name = "anomalon_operads_contracts_bridge"
    existing = sys.modules.get(module_name)
    if existing is not None:
        return existing
    spec = importlib.util.spec_from_file_location(module_name, _CONTRACTS_PATH)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load operads contracts at {_CONTRACTS_PATH}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


_contracts = _load_operads_contracts()

from pfp_operads import (  # noqa: E402
    AUTHORITY_EFFECT_NONE,
    CANONICAL_COLOURS,
    FACET_NAMES,
    SETTLED_SUBCOLOURS,
    Colour,
    DeclarationFacet,
    DeliberationReceipt,
    ExecutorBindingFacet,
    LifecycleFacets,
    Ok,
    PortColour,
    Refusal,
    RefusalCode,
    Result,
    SchemaBindingFacet,
    Terms,
    TermsFacet,
    ValidationFacet,
    canonical_json,
    check_exact_subcolour,
    check_facet_names,
    check_port_refines_base,
    check_tree_refines_coarse,
    erase,
    parse_port,
    parse_subcolour,
    refines,
    sha256_canonical,
)

BigRationalThresholdGateV1 = _contracts.BigRationalThresholdGateV1
DAY_US = _contracts.DAY_US
ImmuneScreenDisposition = _contracts.ImmuneScreenDisposition
ImmuneScreenPort = _contracts.ImmuneScreenPort
ImmuneScreenRefusalV1 = _contracts.ImmuneScreenRefusalV1
ImmuneScreenRequestV1 = _contracts.ImmuneScreenRequestV1
ImmuneScreenVerdictV1 = _contracts.ImmuneScreenVerdictV1
ThresholdGateReceiptV1 = _contracts.ThresholdGateReceiptV1

OEOP_C10_COLOURS: Final[tuple[str, ...]] = CANONICAL_COLOURS
OEOP_SETTLED_SUBCOLOURS: Final[tuple[str, ...]] = SETTLED_SUBCOLOURS
OEOP_FACET_NAMES: Final[tuple[str, ...]] = FACET_NAMES
OEOP_DDC_LETTERS: Final[tuple[str, ...]] = ("E", "R", "C", "I", "Λ", "D", "M", "T")
_OEOP_DDC_SET: Final[frozenset[str]] = frozenset(OEOP_DDC_LETTERS)
FORBIDDEN_SIGNAL2_OBSERVERS: Final[frozenset[str]] = frozenset(
    {"MODEL", "LLM", "AGENT", "DETECTOR", "MATCHER", "derived_from_signal1"}
)
_FORBIDDEN_SIGNAL2_OBSERVERS_NORMALIZED: Final[frozenset[str]] = frozenset(
    obs.strip().lower() for obs in FORBIDDEN_SIGNAL2_OBSERVERS
)


def normalize_ddc_letter(raw: object) -> Result[str]:
    """Validate and normalize one DdcOp letter in the closed 8-letter alphabet."""
    if type(raw) is not str:
        return Refusal(
            code=RefusalCode.INVALID_COLOUR,
            message=f"DdcOp letter must be str, got {type(raw).__name__}",
            detail={"raw_type": type(raw).__name__},
        )
    if raw == "Lambda":
        return Ok("Λ")
    if raw in _OEOP_DDC_SET:
        return Ok(raw)
    return Refusal(
        code=RefusalCode.INVALID_COLOUR,
        message=f"DdcOp letter {raw!r} is outside closed 8-letter alphabet",
        detail={"letter": raw},
    )


def check_ddc_sequence(letters: object) -> Result[tuple[str, ...]]:
    """Validate a non-empty sequence of DdcOp letters (rejects legacy 'CP')."""
    if not isinstance(letters, Sequence) or isinstance(letters, (str, bytes, bytearray, memoryview)):
        return Refusal(
            code=RefusalCode.INVALID_COLOUR,
            message="DdcOp trace must be a sequence of letter strings",
        )
    if len(letters) == 0:
        return Refusal(
            code=RefusalCode.INVALID_COLOUR,
            message="DdcOp trace must be non-empty",
        )
    normalized: list[str] = []
    for item in letters:
        res = normalize_ddc_letter(item)
        if isinstance(res, Refusal):
            return res
        normalized.append(res.value)
    return Ok(tuple(normalized))


@dataclass(frozen=True)
class OeopParityReceipt:
    """Deterministic non-authoritative receipt emitted by the OEOP parity bridge."""

    receipt_id: str
    holds_on: tuple[str, ...]
    supplies_terms: tuple[str, ...]
    outcome: str
    disposition: str | None
    refusal_code: str | None
    terms_facet: TermsFacet
    digest_sha256: str
    authority_effect: str = AUTHORITY_EFFECT_NONE
    authorized_by: None = None

    def __post_init__(self) -> None:
        if type(self.receipt_id) is not str or not self.receipt_id.strip():
            raise ValueError("receipt_id must be a non-empty str")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("authority_effect must remain 'None'")
        if self.authorized_by is not None:
            raise ValueError("authorized_by must remain None")
        if not isinstance(self.terms_facet, TermsFacet):
            raise TypeError("terms_facet must be a TermsFacet")
        if self.outcome not in ("OK", "REFUSED"):
            raise ValueError("outcome must be 'OK' or 'REFUSED'")
        if self.outcome == "OK":
            if self.refusal_code is not None:
                raise ValueError("OK receipt must have refusal_code=None")
            if type(self.disposition) is not str or not self.disposition.strip():
                raise ValueError("OK receipt must carry a non-empty disposition")
        else:
            if type(self.refusal_code) is not str or not self.refusal_code.strip():
                raise ValueError("REFUSED receipt must carry a non-empty refusal_code")
            if self.disposition is not None:
                raise ValueError("REFUSED receipt must have disposition=None")
            if self.terms_facet is TermsFacet.HELD:
                raise ValueError("REFUSED receipt cannot hold TermsFacet.HELD")
        if type(self.holds_on) is not tuple or not self.holds_on or not all(
            type(x) is str and x.strip() for x in self.holds_on
        ):
            raise ValueError("holds_on must contain non-empty strings")
        if type(self.supplies_terms) is not tuple or not self.supplies_terms or not all(
            type(x) is str and x.strip() for x in self.supplies_terms
        ):
            raise ValueError("supplies_terms must contain non-empty strings")
        expected = self.compute_digest()
        if self.digest_sha256 != expected:
            raise ValueError("OeopParityReceipt digest_sha256 mismatch")

    def canonical_payload(self) -> str:
        body = {
            "authority_effect": self.authority_effect,
            "authorized_by": self.authorized_by,
            "disposition": self.disposition,
            "holds_on": list(self.holds_on),
            "outcome": self.outcome,
            "receipt_id": self.receipt_id,
            "refusal_code": self.refusal_code,
            "supplies_terms": list(self.supplies_terms),
            "terms_facet": self.terms_facet.value,
        }
        return json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True)

    def compute_digest(self) -> str:
        return hashlib.sha256(self.canonical_payload().encode("utf-8")).hexdigest()

    @classmethod
    def create(
        cls,
        *,
        receipt_id: str,
        holds_on: Sequence[str],
        supplies_terms: Sequence[str],
        outcome: str,
        disposition: str | None,
        refusal_code: str | None,
        terms_facet: TermsFacet,
    ) -> OeopParityReceipt:
        terms_obj = Terms(holds_on=tuple(holds_on), authority_effect=AUTHORITY_EFFECT_NONE)
        clean_supplies = tuple(supplies_terms)
        body = {
            "authority_effect": AUTHORITY_EFFECT_NONE,
            "authorized_by": None,
            "disposition": disposition,
            "holds_on": list(terms_obj.holds_on),
            "outcome": outcome,
            "receipt_id": receipt_id,
            "refusal_code": refusal_code,
            "supplies_terms": list(clean_supplies),
            "terms_facet": terms_facet.value,
        }
        payload = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        return cls(
            receipt_id=receipt_id,
            holds_on=terms_obj.holds_on,
            supplies_terms=clean_supplies,
            outcome=outcome,
            disposition=disposition,
            refusal_code=refusal_code,
            terms_facet=terms_facet,
            digest_sha256=digest,
            authority_effect=AUTHORITY_EFFECT_NONE,
            authorized_by=None,
        )


class OeopImmuneScreenAdapter:
    """Concrete ImmuneScreenPort bridge supporting AllowDiagnostic, Quarantine, and TWO_SIGNAL_COLLAPSE."""

    def __init__(
        self,
        *,
        max_lineage_depth: int = 8,
        quarantine_tokens: tuple[bytes, ...] = (b"FORBIDDEN_BYPASS", b"XRX_MUTATION"),
    ) -> None:
        if type(max_lineage_depth) is not int or max_lineage_depth < 0:
            raise ValueError("max_lineage_depth must be a non-negative exact int")
        self.max_lineage_depth = max_lineage_depth
        self.quarantine_tokens = quarantine_tokens

    def screen_candidate(
        self, req: ImmuneScreenRequestV1
    ) -> ImmuneScreenVerdictV1 | ImmuneScreenRefusalV1:
        if not isinstance(req, ImmuneScreenRequestV1):
            return ImmuneScreenRefusalV1(
                reason_code="INVALID_REQUEST",
                message="req must be ImmuneScreenRequestV1",
            )
        if not req.digest_matches_bytes():
            return ImmuneScreenRefusalV1(
                reason_code="DIGEST_MISMATCH",
                message="candidate_sha256 does not match canonical_bytes",
                terms_id=req.terms_id,
            )
        if req.lineage_depth > self.max_lineage_depth:
            return ImmuneScreenRefusalV1(
                reason_code="LINEAGE_DEPTH_EXCEEDED",
                message="lineage_depth exceeds declared bound",
                terms_id=req.terms_id,
            )
        for token in self.quarantine_tokens:
            if token in req.canonical_bytes:
                return ImmuneScreenVerdictV1(
                    disposition=ImmuneScreenDisposition.Quarantine,
                    candidate_sha256=req.candidate_sha256,
                    terms_id=req.terms_id,
                    rule_id="OEOP_TOKEN_GUARD",
                    reason_code="QUARANTINE_TOKEN_MATCHED",
                    authority_effect=AUTHORITY_EFFECT_NONE,
                )
        return ImmuneScreenVerdictV1(
            disposition=ImmuneScreenDisposition.AllowDiagnostic,
            candidate_sha256=req.candidate_sha256,
            terms_id=req.terms_id,
            authority_effect=AUTHORITY_EFFECT_NONE,
        )

    def evaluate_two_signal(
        self,
        req: ImmuneScreenRequestV1,
        *,
        signal1: object,
        signal2: object,
        observer_id: str | None = None,
        rule_id: str = "OEOP_TWO_SIGNAL_001",
        reason_code: str = "SIGNAL1_AND_SIGNAL2_CONFIRMED",
    ) -> ImmuneScreenVerdictV1 | ImmuneScreenRefusalV1:
        """Apply two-signal screen: signal2 alone or non-independent observer triggers TWO_SIGNAL_COLLAPSE."""
        if type(signal1) is not bool or type(signal2) is not bool:
            return ImmuneScreenRefusalV1(
                reason_code="INVALID_SIGNAL_TYPE",
                message="signal1 and signal2 must be exact bool",
                terms_id=req.terms_id if isinstance(req, ImmuneScreenRequestV1) else "",
            )
        base_outcome = self.screen_candidate(req)
        if isinstance(base_outcome, ImmuneScreenRefusalV1):
            return base_outcome
        if observer_id is not None and type(observer_id) is not str:
            return ImmuneScreenRefusalV1(
                reason_code="INVALID_OBSERVER_ID",
                message="observer_id must be str or None",
                terms_id=req.terms_id,
            )
        if (
            signal2
            and observer_id is not None
            and observer_id.strip().lower() in _FORBIDDEN_SIGNAL2_OBSERVERS_NORMALIZED
        ):
            return ImmuneScreenRefusalV1(
                reason_code="TWO_SIGNAL_COLLAPSE",
                message="Signal 2 observer is not independent of Signal 1",
                terms_id=req.terms_id,
            )
        if signal2 and not signal1:
            return ImmuneScreenRefusalV1(
                reason_code="TWO_SIGNAL_COLLAPSE",
                message="Signal 2 without independent Signal 1 triggers TWO_SIGNAL_COLLAPSE",
                terms_id=req.terms_id,
            )
        if signal1 and signal2:
            return ImmuneScreenVerdictV1(
                disposition=ImmuneScreenDisposition.Quarantine,
                candidate_sha256=req.candidate_sha256,
                terms_id=req.terms_id,
                rule_id=rule_id,
                reason_code=reason_code,
                authority_effect=AUTHORITY_EFFECT_NONE,
            )
        return base_outcome


def verify_oeop_bridge_bundle(
    *,
    receipt_id: str,
    fine_leaves: Sequence[object],
    fine_root: object,
    coarse_inputs: Sequence[object],
    coarse_output: object,
    facet_mapping: dict[str, str],
    ddc_letters: Sequence[object],
    screen_request: ImmuneScreenRequestV1,
    signal1: bool = False,
    signal2: bool = False,
    observer_id: str | None = "HOST",
) -> OeopParityReceipt:
    """Run all OEOP Stratum-1/2 parity checks and emit a single Receipt."""
    holds_on = ("closed_c10", "op18_subcolours", "terms_facet", "ddc_8", "immune_screen_port")
    supplies_terms = ("OeopParityReceipt", "AuthorityEffect=None")

    tree_res = check_tree_refines_coarse(fine_leaves, fine_root, coarse_inputs, coarse_output)
    if isinstance(tree_res, Refusal):
        return OeopParityReceipt.create(
            receipt_id=receipt_id,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
            outcome="REFUSED",
            disposition=None,
            refusal_code=tree_res.code.value,
            terms_facet=TermsFacet.UNHELD,
        )

    facets_res = LifecycleFacets.parse(facet_mapping)
    if isinstance(facets_res, Refusal):
        return OeopParityReceipt.create(
            receipt_id=receipt_id,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
            outcome="REFUSED",
            disposition=None,
            refusal_code=facets_res.code.value,
            terms_facet=TermsFacet.UNHELD,
        )

    ddc_res = check_ddc_sequence(ddc_letters)
    refused_facet = (
        TermsFacet.RETIRED if facets_res.value.terms is TermsFacet.RETIRED else TermsFacet.UNHELD
    )
    if isinstance(ddc_res, Refusal):
        return OeopParityReceipt.create(
            receipt_id=receipt_id,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
            outcome="REFUSED",
            disposition=None,
            refusal_code=ddc_res.code.value,
            terms_facet=refused_facet,
        )

    adapter = OeopImmuneScreenAdapter()
    screen_res = adapter.evaluate_two_signal(
        screen_request,
        signal1=signal1,
        signal2=signal2,
        observer_id=observer_id,
    )
    if isinstance(screen_res, ImmuneScreenRefusalV1):
        return OeopParityReceipt.create(
            receipt_id=receipt_id,
            holds_on=holds_on,
            supplies_terms=supplies_terms,
            outcome="REFUSED",
            disposition=None,
            refusal_code=screen_res.reason_code,
            terms_facet=refused_facet,
        )

    return OeopParityReceipt.create(
        receipt_id=receipt_id,
        holds_on=holds_on,
        supplies_terms=supplies_terms,
        outcome="OK",
        disposition=screen_res.disposition.value,
        refusal_code=None,
        terms_facet=facets_res.value.terms,
    )


__all__ = [
    "AUTHORITY_EFFECT_NONE",
    "BigRationalThresholdGateV1",
    "Colour",
    "DAY_US",
    "DeclarationFacet",
    "DeliberationReceipt",
    "ExecutorBindingFacet",
    "FORBIDDEN_SIGNAL2_OBSERVERS",
    "ImmuneScreenDisposition",
    "ImmuneScreenPort",
    "ImmuneScreenRefusalV1",
    "ImmuneScreenRequestV1",
    "ImmuneScreenVerdictV1",
    "LifecycleFacets",
    "OEOP_C10_COLOURS",
    "OEOP_DDC_LETTERS",
    "OEOP_FACET_NAMES",
    "OEOP_SETTLED_SUBCOLOURS",
    "OeopImmuneScreenAdapter",
    "OeopParityReceipt",
    "Ok",
    "PortColour",
    "Refusal",
    "RefusalCode",
    "SchemaBindingFacet",
    "Terms",
    "TermsFacet",
    "ThresholdGateReceiptV1",
    "ValidationFacet",
    "canonical_json",
    "check_ddc_sequence",
    "check_exact_subcolour",
    "check_facet_names",
    "check_port_refines_base",
    "check_tree_refines_coarse",
    "erase",
    "normalize_ddc_letter",
    "parse_port",
    "parse_subcolour",
    "refines",
    "sha256_canonical",
    "verify_oeop_bridge_bundle",
]
