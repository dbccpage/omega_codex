"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/mub_domain_ownership.rs
Rust SHA-256: c54bdac8cb012679971af7c9a1b06b2b331c52ea2bce46cfc8da0e5a2838e7b8
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Mapping, Sequence

RUST_SOURCE_PATH = "src/mub_domain_ownership.rs"
RUST_SOURCE_SHA256 = "c54bdac8cb012679971af7c9a1b06b2b331c52ea2bce46cfc8da0e5a2838e7b8"
PORT_STATUS = "mechanical_python_mirror"


class RustPortPending(NotImplementedError):
    """Raised when a Rust implementation body still needs a semantic Python port."""

    pass


@dataclass(frozen=True)
class RustDeclaration:
    kind: str
    name: str
    detail: Mapping[str, Any] = field(default_factory=dict)


class MubSemanticSurfaceV1(Enum):
    DomainCarrier = "DomainCarrier"
    ExactMubArithmetic = "ExactMubArithmetic"
    PrimitiveMap = "PrimitiveMap"
    ExactRuntimeAdapter = "ExactRuntimeAdapter"
    FeasibilityWallFunctional = "FeasibilityWallFunctional"
    ExactGtocEvaluation = "ExactGtocEvaluation"
    TerminalVocabulary = "TerminalVocabulary"
    AuthorityCertificateBoundary = "AuthorityCertificateBoundary"
    ApacheWallVerificationEvidence = "ApacheWallVerificationEvidence"


class MubSemanticOwnerV1(Enum):
    OmegaMub = "OmegaMub"
    OmegaFunctional = "OmegaFunctional"
    OmegaPipeline = "OmegaPipeline"
    OmegaState = "OmegaState"
    OmegaCertifiers = "OmegaCertifiers"
    MubApacheEvidence = "MubApacheEvidence"


class MubOwnershipRoleV1(Enum):
    CanonicalDomainOwner = "CanonicalDomainOwner"
    SharedRuntimeOwner = "SharedRuntimeOwner"
    AuthorityBoundaryOwner = "AuthorityBoundaryOwner"
    EvidenceProviderOnly = "EvidenceProviderOnly"


class MubConversionClassV1(Enum):
    IdentityPreservingImport = "IdentityPreservingImport"
    EvidenceOnlyComparison = "EvidenceOnlyComparison"
    ForbiddenLossyPromotion = "ForbiddenLossyPromotion"


class MubOwnershipContractError(Enum):
    pass


@dataclass
class MubConversionRecordV1:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class MubOwnershipRecordV1:
    fields: Mapping[str, Any] = field(default_factory=dict)


def canonical_ledger_has_one_domain_owner_and_no_duplicate_surface(
    *args: Any, **kwargs: Any
) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/mub_domain_ownership.rs::canonical_ledger_has_one_domain_owner_and_no_duplicate_surface"
    )


def validate_mub_ownership_contract_v1(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/mub_domain_ownership.rs::validate_mub_ownership_contract_v1"
    )


RUST_DECLARATIONS = [
    {
        "kind": "enum",
        "name": "MubSemanticSurfaceV1",
        "detail": {
            "variants": [
                "DomainCarrier",
                "ExactMubArithmetic",
                "PrimitiveMap",
                "ExactRuntimeAdapter",
                "FeasibilityWallFunctional",
                "ExactGtocEvaluation",
                "TerminalVocabulary",
                "AuthorityCertificateBoundary",
                "ApacheWallVerificationEvidence",
            ]
        },
    },
    {
        "kind": "enum",
        "name": "MubSemanticOwnerV1",
        "detail": {
            "variants": [
                "OmegaMub",
                "OmegaFunctional",
                "OmegaPipeline",
                "OmegaState",
                "OmegaCertifiers",
                "MubApacheEvidence",
            ]
        },
    },
    {
        "kind": "enum",
        "name": "MubOwnershipRoleV1",
        "detail": {
            "variants": [
                "CanonicalDomainOwner",
                "SharedRuntimeOwner",
                "AuthorityBoundaryOwner",
                "EvidenceProviderOnly",
            ]
        },
    },
    {
        "kind": "enum",
        "name": "MubConversionClassV1",
        "detail": {
            "variants": [
                "IdentityPreservingImport",
                "EvidenceOnlyComparison",
                "ForbiddenLossyPromotion",
            ]
        },
    },
    {"kind": "enum", "name": "MubOwnershipContractError", "detail": {"variants": []}},
    {"kind": "struct", "name": "MubConversionRecordV1", "detail": {}},
    {"kind": "struct", "name": "MubOwnershipRecordV1", "detail": {}},
    {
        "kind": "function",
        "name": "canonical_ledger_has_one_domain_owner_and_no_duplicate_surface",
        "detail": {},
    },
    {"kind": "function", "name": "validate_mub_ownership_contract_v1", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_contracts/src/mub_domain_ownership.rs
# Rust sha256: c54bdac8cb012679971af7c9a1b06b2b331c52ea2bce46cfc8da0e5a2838e7b8
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from enum import Enum  # noqa: E402


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


# The Rust value is intentionally not guessed by the structural mirror.
MUB_OWNERSHIP_CONTRACT_ID_V1: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
CANONICAL_MUB_DOMAIN_OWNER_V1: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
APACHE_MUB_EVIDENCE_PROVIDER_V1: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
MUB_OWNERSHIP_LEDGER_V1: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
MUB_CONVERSION_LEDGER_V1: Any = None


# END GENERATED RUST SURFACE
