"""Typed semantic contract for research objects (Prime 001 style adapter soundness).

Makes silent failures impossible for:
- linear object sold as quadratic form
- L2 evidence discharging C2 obligation (without declared embedding witness)
- carrier tested != carrier evaluated
- raw eigenvalues without normalization
- support transport law violations
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
import re
from typing import Any, Sequence


class OperatorType(str, Enum):
    LINEAR = "linear"
    QUADRATIC = "quadratic"
    NONLINEAR = "nonlinear"


class TopologyClass(str, Enum):
    C0 = "C0"
    L2 = "L2"
    C1 = "C1"
    C2 = "C2"
    H1 = "H1"
    H2 = "H2"
    OTHER = "other"


class SemanticInvariantFailed(Exception):
    """Typed refusal when a semantic contract is violated."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


@dataclass(frozen=True)
class SupportDomain:
    """Interval support [lo, hi] for a test function or generator."""

    lo: float
    hi: float

    def width(self) -> float:
        return self.hi - self.lo

    def contains_interval(self, other: "SupportDomain", *, tol: float = 1e-12) -> bool:
        return self.lo <= other.lo + tol and self.hi + tol >= other.hi


@dataclass(frozen=True)
class TopologyEmbeddingWitness:
    """Explicit, domain-parameterized permission to discharge obligation topology.

    Generic scalar ranks (H1=C1, L2>C0, …) are refused. An embedding is only
    accepted when the contract declares a witness with matching from/to classes
    and non-empty domain/dimension assumptions. The kernel does not invent
    Sobolev embeddings.
    """

    from_topology: TopologyClass
    to_topology: TopologyClass
    domain: str
    dimension: str
    assumptions: tuple[str, ...]
    citation_or_proof_id: str

    def __post_init__(self) -> None:
        if not self.domain or not self.dimension:
            raise SemanticInvariantFailed(
                "EMBEDDING_WITNESS_INCOMPLETE",
                "domain and dimension are required on TopologyEmbeddingWitness",
            )
        if not self.assumptions:
            raise SemanticInvariantFailed(
                "EMBEDDING_WITNESS_INCOMPLETE",
                "assumptions tuple must be non-empty (no free generic rankings)",
            )
        if not self.citation_or_proof_id:
            raise SemanticInvariantFailed(
                "EMBEDDING_WITNESS_INCOMPLETE",
                "citation_or_proof_id required",
            )


@dataclass(frozen=True)
class SemanticContract:
    """Generic typed description of a mathematical research object under evaluation."""

    carrier_id: str
    carrier_definition_hash: str
    operator_type: OperatorType
    support_domain: SupportDomain
    # law: support of convolution/product object relative to generator support
    support_transport_law: str
    topology: TopologyClass
    norm_or_mass_form: str | None
    normalization: str | None
    representation_paths: tuple[str, ...] = ()
    required_commuting_identities: tuple[str, ...] = ()
    authority_effect: str = "None"
    # optional obligation topology (what the claim asserts)
    obligation_topology: TopologyClass | None = None
    # explicit embeddings only — never inferred ranks
    topology_embeddings: tuple[TopologyEmbeddingWitness, ...] = ()
    # evaluation carrier (must match carrier_id if both set)
    evaluation_carrier_id: str | None = None
    metadata: dict[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise SemanticInvariantFailed(
                "AUTHORITY_EFFECT_NOT_NONE",
                "SemanticContract may only carry authority_effect='None'; "
                f"got {self.authority_effect!r}",
            )


def support_of_convolution_self(generator: SupportDomain) -> SupportDomain:
    """Minkowski sum: supp g ⊂ [a,b] ⇒ supp(g*g) ⊂ [2a, 2b] (convolution-with-self)."""
    return SupportDomain(2.0 * generator.lo, 2.0 * generator.hi)


def support_of_autocorrelation_reflected(generator: SupportDomain) -> SupportDomain:
    """Reflected autocorrelation: supp g ⊂ [a,b] ⇒ supp(g * g̃) ⊂ [a-b, b-a].

    This is the generic support for objects tied to |ĝ|² / autocorrelation with
    reflection. For symmetric [-L,L] it coincides with [-2L,2L]; for asymmetric
    generators it does not equal [2a,2b].
    """
    a, b = generator.lo, generator.hi
    return SupportDomain(a - b, b - a)


# Backward-compatible name (deprecated): historically mislabeled autocorrelation.
def support_of_autocorrelation(generator: SupportDomain) -> SupportDomain:
    """Deprecated alias — prefer support_of_convolution_self."""
    return support_of_convolution_self(generator)


_SUPPORTED_LAWS = frozenset(
    {
        "convolution_self",
        "autocorrelation_reflected",
        # deprecated alias for C001-class fixtures that meant g*g
        "autocorrelation_double",
    }
)


def required_support_for_law(generator: SupportDomain, law: str) -> SupportDomain:
    if law in ("convolution_self", "autocorrelation_double"):
        return support_of_convolution_self(generator)
    if law == "autocorrelation_reflected":
        return support_of_autocorrelation_reflected(generator)
    raise SemanticInvariantFailed(
        "UNKNOWN_SUPPORT_LAW",
        f"unsupported support_transport_law={law!r}; "
        f"known={sorted(_SUPPORTED_LAWS)}",
    )


def validate_support_transport(
    generator: SupportDomain,
    assembled: SupportDomain,
    *,
    law: str = "convolution_self",
) -> None:
    if law not in _SUPPORTED_LAWS:
        raise SemanticInvariantFailed(
            "UNKNOWN_SUPPORT_LAW",
            f"unsupported support_transport_law={law!r}",
        )
    required = required_support_for_law(generator, law)
    if not assembled.contains_interval(required):
        raise SemanticInvariantFailed(
            "SUPPORT_TRANSPORT_VIOLATION",
            f"assembled {assembled} does not cover required {required} "
            f"from generator {generator} under {law}",
        )
    if assembled.width() + 1e-12 < required.width():
        raise SemanticInvariantFailed(
            "SUPPORT_TRUNCATION",
            f"assembled width {assembled.width()} < required {required.width()}",
        )


def validate_operator_type_for_gram(contract: SemanticContract) -> None:
    if contract.operator_type != OperatorType.QUADRATIC:
        raise SemanticInvariantFailed(
            "LINEAR_AS_QUADRATIC",
            f"Gram/quadratic form requires operator_type=quadratic, got {contract.operator_type}",
        )


def validate_topology_obligation(contract: SemanticContract) -> None:
    """Discharge only by identity or explicit TopologyEmbeddingWitness.

    No scalar rank ladder. Unknown comparisons refuse.
    """
    if contract.obligation_topology is None:
        return
    if contract.topology == contract.obligation_topology:
        return
    # Look for an explicit embedding witness from evidence → obligation
    for w in contract.topology_embeddings:
        if (
            w.from_topology == contract.topology
            and w.to_topology == contract.obligation_topology
        ):
            return
    raise SemanticInvariantFailed(
        "TOPOLOGY_OBLIGATION_MISMATCH",
        f"evidence topology {contract.topology.value} cannot discharge "
        f"obligation {contract.obligation_topology.value} without an explicit "
        f"TopologyEmbeddingWitness (no generic rank ladder; refused)",
    )


def validate_carrier_match(contract: SemanticContract) -> None:
    if (
        contract.evaluation_carrier_id is not None
        and contract.evaluation_carrier_id != contract.carrier_id
    ):
        raise SemanticInvariantFailed(
            "CARRIER_MISMATCH",
            f"tested carrier {contract.carrier_id!r} != "
            f"evaluated carrier {contract.evaluation_carrier_id!r}",
        )


def validate_eigen_normalization(contract: SemanticContract, *, claiming_eigenvalue: bool) -> None:
    if not claiming_eigenvalue:
        return
    if not contract.normalization or not contract.norm_or_mass_form:
        raise SemanticInvariantFailed(
            "EIGEN_WITHOUT_NORMALIZATION",
            "eigenvalue claims require normalization and norm_or_mass_form",
        )


def validate_class_not_silent_slice(
    *,
    claimed_class: str,
    actual_class: str,
) -> None:
    if claimed_class == "A_N_slice" and actual_class == "A_N_square":
        raise SemanticInvariantFailed(
            "SQUARE_AS_SLICE",
            "A_N^square work must not be labeled A_N^slice without bridge",
        )


def validate_contract(
    contract: SemanticContract,
    *,
    assembled_support: SupportDomain | None = None,
    claiming_gram: bool = False,
    claiming_eigenvalue: bool = False,
    claimed_class: str | None = None,
    actual_class: str | None = None,
) -> None:
    """Run all core semantic invariants for a contract instance."""
    if not contract.carrier_id or not contract.carrier_definition_hash:
        raise SemanticInvariantFailed(
            "MISSING_CARRIER",
            "carrier_id and carrier_definition_hash are required",
        )
    if claiming_gram:
        validate_operator_type_for_gram(contract)
    validate_topology_obligation(contract)
    validate_carrier_match(contract)
    validate_eigen_normalization(contract, claiming_eigenvalue=claiming_eigenvalue)
    if assembled_support is not None:
        validate_support_transport(
            contract.support_domain,
            assembled_support,
            law=contract.support_transport_law,
        )
    if claimed_class is not None and actual_class is not None:
        validate_class_not_silent_slice(
            claimed_class=claimed_class, actual_class=actual_class
        )
    if contract.required_commuting_identities and not contract.representation_paths:
        raise SemanticInvariantFailed(
            "COMMUTING_IDS_WITHOUT_PATHS",
            "required_commuting_identities need declared representation_paths",
        )


def require_commuting_paths(
    contract: SemanticContract,
    available_paths: Sequence[str],
) -> None:
    missing = [p for p in contract.representation_paths if p not in available_paths]
    if missing:
        raise SemanticInvariantFailed(
            "MISSING_REPRESENTATION_PATH",
            f"missing paths {missing}; have {list(available_paths)}",
        )


def validate_no_certificate_under_sampled_m4(payload: dict[str, Any]) -> None:
    """Refuse certificate fields anywhere inside a sampled-M4 scope.

    A nested sampled flag starts a scope; a false child flag cannot cancel an
    enclosing sampled premise. This checks literal fields, not mathematical
    validity of a payload that happens to avoid them.
    """
    forbidden_substrings = (
        "interval_" + "cert",
        "certified_" + "positive",
        "cert_" + "at_",
        "certified_" + "at_",
        "interval_cert_" + "assembly",
    )
    def visit(value: Any, sampled: bool, location: str) -> None:
        if isinstance(value, dict):
            sampled = sampled or bool(value.get("sampled_m4_used", False))
            for key, child in value.items():
                key_lower = str(key).lower()
                path = f"{location}.{key}"
                forbidden_key = any(tok in key_lower for tok in forbidden_substrings)
                forbidden_status = key_lower == "certificate_status" and child != "NOT_CERTIFIED"
                forbidden_value = isinstance(child, str) and any(
                    tok in child.lower() for tok in ("interval_" + "cert", "certified_" + "positive")
                )
                if sampled and (forbidden_key or forbidden_status or forbidden_value):
                    raise SemanticInvariantFailed(
                        "CERTIFICATE_KEY_UNDER_SAMPLED_M4",
                        f"forbidden certificate field at {path} with sampled_m4_used=True",
                    )
                visit(child, sampled, path)
        elif isinstance(value, list):
            for index, child in enumerate(value):
                visit(child, sampled, f"{location}[{index}]")

    visit(payload, False, "$")


def validate_no_sl02a_resurrection(node_or_claim: dict[str, Any]) -> None:
    """SL-02a and SL-02a-origin were refuted by CX_ORIGIN_JET_C2.

    They cannot be resurrected as PROVED or PROOF_CANDIDATE under the old ID.
    Any replacement must use a NEW ID (such as EC-DENSITY-C2).
    """
    cid = str(node_or_claim.get("id") or node_or_claim.get("claim_id") or "").strip()
    status = str(node_or_claim.get("status") or "").upper().strip()
    if cid in {"SL-02a", "SL-02a-origin", "SL02a", "SL02a-origin", "SL02_ORIGIN_DENSITY"}:
        if status in {"PROVED", "PROOF_CANDIDATE", "TRUE", "ACCEPTED", "VALID"}:
            raise SemanticInvariantFailed(
                "SL02A_RESURRECTION_REFUSED",
                f"Attempted to resurrect refuted claim {cid} as {status}. "
                "Any replacement must carry a new ID (such as EC-DENSITY-C2).",
            )


def validate_gram_result_conditionality(result: dict[str, Any]) -> None:
    """Check explicit status consistency before requiring a scoped disclaimer.

    Neither a title nor an enclosing NOT_CERTIFIED field can mask a nested
    certificate claim. Passing these literal checks grants no claim authority.
    """
    def reject_conflicts(value: Any, location: str) -> None:
        if isinstance(value, dict):
            for key, child in value.items():
                path = f"{location}.{key}"
                normalized = child.strip().upper() if isinstance(child, str) else child
                contradiction = (
                    (key == "certificate_status" and normalized != "NOT_CERTIFIED")
                    or (key == "kind" and normalized == "CERTIFICATE")
                    or (key == "status" and isinstance(normalized, str)
                        and normalized in {"CERTIFIED", "CERTIFIED_" + "POSITIVE", "PROVED", "PROVEN"})
                )
                if contradiction:
                    raise SemanticInvariantFailed(
                        "GRAM_PSD_MISSING_CONDITIONALITY",
                        f"contradictory Path B certificate field at {path}: {child!r}",
                    )
                reject_conflicts(child, path)
        elif isinstance(value, list):
            for index, child in enumerate(value):
                reject_conflicts(child, f"{location}[{index}]")

    reject_conflicts(result, "$")
    qualifier = re.compile(r"\b(?:not_certified|conditional|replay|unverified|experimental)\b")
    found = False
    for field_name in ("certificate_status", "status", "kind", "notes", "note", "title", "conditionality"):
        val = str(result.get(field_name, "")).lower()
        if qualifier.search(val):
            found = True
            break
    if not found:
        raise SemanticInvariantFailed(
            "GRAM_PSD_MISSING_CONDITIONALITY",
            f"Path B Gram result {result.get('id', result.get('title', ''))} lacks conditionality token (must carry NOT_CERTIFIED, conditional, etc.)",
        )
