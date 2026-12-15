"""Structural Python mirror for ``omega_engine/crates/omega_state/src/operator_registry_runtime.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_state/src/operator_registry_runtime.rs
# Rust sha256: a4e2e54ea5e594c65089ee8fe04e17cab61e3e5a2b34990c529889185e7e535a
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
from enum import Enum
from typing import Any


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
S02_001_ADMISSION_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_PACKET_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_CLASSIFICATION_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_RECEIPT_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_FROZEN_BASE: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_TARGET: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_OPERATOR_ID: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_SEMANTIC_CONTRACT_ID: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_FIXTURE_BINDING_ID: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_MODEL_BINDING_ID: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_FIXTURE_ADAPTER_ID: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_MODEL_ADAPTER_ID: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_MODEL_PROFILE_ID: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_INPUT_FAMILY: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_OUTPUT_FAMILY: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_OBSERVER_DOMAIN: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_STATE_DOMAIN: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_EVIDENCE_CEILING: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_SOURCE_MANIFEST: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
S02_001_WRITE_SURFACE: Any = None


@dataclass(init=False)
class OperatorRegistryPacketV1(_RustSurfaceObject):
    """Structural mirror of Rust ``OperatorRegistryPacketV1``."""

    schema_version: Any = None
    packet_id: Any = None
    frozen_base: Any = None
    target_sprint: Any = None
    source_manifest: Any = None
    budgets: Any = None
    evidence_ceiling: Any = None
    observer: Any = None
    producer_id: Any = None
    evaluator_id: Any = None
    authority_witness_id: Any = None
    prior_work_ledger: Any = None
    registry: Any = None
    input: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "packet_id",
            "frozen_base",
            "target_sprint",
            "source_manifest",
            "budgets",
            "evidence_ceiling",
            "observer",
            "producer_id",
            "evaluator_id",
            "authority_witness_id",
            "prior_work_ledger",
            "registry",
            "input",
        )
        if len(args) > len(names):
            raise TypeError(
                "OperatorRegistryPacketV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_state/src/operator_registry_runtime.rs::validate"
    )


@dataclass(init=False)
class OperatorRegistryAdmissionV1(_RustSurfaceObject):
    """Structural mirror of Rust ``OperatorRegistryAdmissionV1``."""

    schema_version: Any = None
    packet: Any = None
    packet_sha256: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("schema_version", "packet", "packet_sha256")
        if len(args) > len(names):
            raise TypeError(
                "OperatorRegistryAdmissionV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


RegistrySurvivorRouteV1 = Enum(
    "RegistrySurvivorRouteV1",
    {
        "OperatorNeeded": "OperatorNeeded",
        "LiftLicenseNeeded": "LiftLicenseNeeded",
        "InfrastructureFailure": "InfrastructureFailure",
        "InvalidEvidence": "InvalidEvidence",
    },
    type=str,
)
RegistrySurvivorRouteV1.__doc__ = (
    "Structural mirror of Rust ``RegistrySurvivorRouteV1`` variants."
)


@dataclass(init=False)
class GaugeRunReceiptV1(_RustSurfaceObject):
    """Structural mirror of Rust ``GaugeRunReceiptV1``."""

    schema_version: Any = None
    binding_id: Any = None
    runtime: Any = None
    adapter_id: Any = None
    input_sha256: Any = None
    output: Any = None
    output_sha256: Any = None
    granted_permissions: Any = None
    actual_writes: Any = None
    evidence_ceiling: Any = None
    network_accessed: Any = None
    credentials_accessed: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "binding_id",
            "runtime",
            "adapter_id",
            "input_sha256",
            "output",
            "output_sha256",
            "granted_permissions",
            "actual_writes",
            "evidence_ceiling",
            "network_accessed",
            "credentials_accessed",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError("GaugeRunReceiptV1 received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class OperatorRegistryClassificationV1(_RustSurfaceObject):
    """Structural mirror of Rust ``OperatorRegistryClassificationV1``."""

    schema_version: Any = None
    packet_id: Any = None
    packet_sha256: Any = None
    observer_sha256: Any = None
    registry_sha256: Any = None
    operator_manifest_sha256: Any = None
    fixture_output_sha256: Any = None
    model_output_sha256: Any = None
    semantic_outputs_equal: Any = None
    permissions_preserved: Any = None
    writes_preserved: Any = None
    evidence_ceiling_preserved: Any = None
    witnesses_preserved: Any = None
    terminal_proposal: Any = None
    survivor_routes: Any = None
    residual_ids: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "packet_id",
            "packet_sha256",
            "observer_sha256",
            "registry_sha256",
            "operator_manifest_sha256",
            "fixture_output_sha256",
            "model_output_sha256",
            "semantic_outputs_equal",
            "permissions_preserved",
            "writes_preserved",
            "evidence_ceiling_preserved",
            "witnesses_preserved",
            "terminal_proposal",
            "survivor_routes",
            "residual_ids",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError(
                "OperatorRegistryClassificationV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class OperatorRegistryProducerReceiptV1(_RustSurfaceObject):
    """Structural mirror of Rust ``OperatorRegistryProducerReceiptV1``."""

    schema_version: Any = None
    producer_id: Any = None
    packet_sha256: Any = None
    registry_sha256: Any = None
    runs: Any = None
    semantic_outputs_equal: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "producer_id",
            "packet_sha256",
            "registry_sha256",
            "runs",
            "semantic_outputs_equal",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError(
                "OperatorRegistryProducerReceiptV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class OperatorRegistryEvaluationReceiptV1(_RustSurfaceObject):
    """Structural mirror of Rust ``OperatorRegistryEvaluationReceiptV1``."""

    schema_version: Any = None
    evaluator_id: Any = None
    producer_id: Any = None
    algorithm: Any = None
    independently_reconstructed_output_sha256: Any = None
    fixture_output_sha256: Any = None
    model_output_sha256: Any = None
    exact_match: Any = None
    semantic_contract_preserved: Any = None
    permissions_preserved: Any = None
    writes_preserved: Any = None
    evidence_ceiling_preserved: Any = None
    witnesses_preserved: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "evaluator_id",
            "producer_id",
            "algorithm",
            "independently_reconstructed_output_sha256",
            "fixture_output_sha256",
            "model_output_sha256",
            "exact_match",
            "semantic_contract_preserved",
            "permissions_preserved",
            "writes_preserved",
            "evidence_ceiling_preserved",
            "witnesses_preserved",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError(
                "OperatorRegistryEvaluationReceiptV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class OperatorRegistryAuthorityWitnessV1(_RustSurfaceObject):
    """Structural mirror of Rust ``OperatorRegistryAuthorityWitnessV1``."""

    schema_version: Any = None
    authority_witness_id: Any = None
    identities_distinct: Any = None
    no_network_or_credentials: Any = None
    no_live_provider_execution: Any = None
    promotion_performed: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "authority_witness_id",
            "identities_distinct",
            "no_network_or_credentials",
            "no_live_provider_execution",
            "promotion_performed",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError(
                "OperatorRegistryAuthorityWitnessV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class OperatorRegistryReplayReceiptV1(_RustSurfaceObject):
    """Structural mirror of Rust ``OperatorRegistryReplayReceiptV1``."""

    schema_version: Any = None
    packet_sha256: Any = None
    first_run_sha256: Any = None
    replay_sha256: Any = None
    deterministic: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "packet_sha256",
            "first_run_sha256",
            "replay_sha256",
            "deterministic",
        )
        if len(args) > len(names):
            raise TypeError(
                "OperatorRegistryReplayReceiptV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class OperatorRegistryTerminalReceiptV1(_RustSurfaceObject):
    """Structural mirror of Rust ``OperatorRegistryTerminalReceiptV1``."""

    schema_version: Any = None
    packet_id: Any = None
    terminal_proposal: Any = None
    survivor_routes: Any = None
    residual_ids: Any = None
    human_promotion_performed: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "packet_id",
            "terminal_proposal",
            "survivor_routes",
            "residual_ids",
            "human_promotion_performed",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError(
                "OperatorRegistryTerminalReceiptV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class OperatorRegistryReceiptBundleV1(_RustSurfaceObject):
    """Structural mirror of Rust ``OperatorRegistryReceiptBundleV1``."""

    schema_version: Any = None
    producer: Any = None
    evaluation: Any = None
    authority_witness: Any = None
    replay: Any = None
    terminal: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "producer",
            "evaluation",
            "authority_witness",
            "replay",
            "terminal",
        )
        if len(args) > len(names):
            raise TypeError(
                "OperatorRegistryReceiptBundleV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class OperatorRegistryExecutionV1(_RustSurfaceObject):
    """Structural mirror of Rust ``OperatorRegistryExecutionV1``."""

    classification: Any = None
    receipts: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("classification", "receipts")
        if len(args) > len(names):
            raise TypeError(
                "OperatorRegistryExecutionV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def execute_and_evaluate_operator_registry_v1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``execute_and_evaluate_operator_registry_v1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_state/src/operator_registry_runtime.rs::execute_and_evaluate_operator_registry_v1"
    )


def independently_evaluate_claimed_operator_registry_v1(
    *args: Any, **kwargs: Any
) -> Any:
    """Structural mirror of Rust callable ``independently_evaluate_claimed_operator_registry_v1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_state/src/operator_registry_runtime.rs::independently_evaluate_claimed_operator_registry_v1"
    )


def operator_registry_observer_sha256_v1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``operator_registry_observer_sha256_v1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_state/src/operator_registry_runtime.rs::operator_registry_observer_sha256_v1"
    )


def operator_registry_packet_sha256_v1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``operator_registry_packet_sha256_v1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_state/src/operator_registry_runtime.rs::operator_registry_packet_sha256_v1"
    )


def operator_registry_sha256_json_v1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``operator_registry_sha256_json_v1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_state/src/operator_registry_runtime.rs::operator_registry_sha256_json_v1"
    )


OperatorRegistryError = Enum(
    "OperatorRegistryError",
    {
        "Contract": "Contract",
        "SchemaMismatch": "SchemaMismatch",
        "EmptyField": "EmptyField",
        "InvalidSha256": "InvalidSha256",
        "NonCanonicalList": "NonCanonicalList",
        "FrozenBaseMismatch": "FrozenBaseMismatch",
        "ScopeExpansion": "ScopeExpansion",
        "SourceManifestMismatch": "SourceManifestMismatch",
        "BudgetOutsideAdmission": "BudgetOutsideAdmission",
        "EvidenceCeilingChanged": "EvidenceCeilingChanged",
        "IdentityCollision": "IdentityCollision",
        "ObserverInvalid": "ObserverInvalid",
        "ObserverContextMismatch": "ObserverContextMismatch",
        "ObserverHashMismatch": "ObserverHashMismatch",
        "PacketHashMismatch": "PacketHashMismatch",
        "RegistryShapeMismatch": "RegistryShapeMismatch",
        "InputFamilyMismatch": "InputFamilyMismatch",
        "ManifestHashMismatch": "ManifestHashMismatch",
        "AdapterUnavailable": "AdapterUnavailable",
        "SemanticContractMismatch": "SemanticContractMismatch",
        "SubstitutionMismatch": "SubstitutionMismatch",
        "EvaluationMismatch": "EvaluationMismatch",
        "ProducerReceiptMismatch": "ProducerReceiptMismatch",
        "ClassificationInvariant": "ClassificationInvariant",
        "ReplayMismatch": "ReplayMismatch",
        "Json": "Json",
    },
    type=str,
)
OperatorRegistryError.__doc__ = (
    "Structural mirror of Rust ``OperatorRegistryError`` variants."
)


# The Rust value is intentionally not guessed by the structural mirror.
fn: Any = None


# END GENERATED RUST SURFACE
