"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/validation/rules.rs
Rust SHA-256: 7bc495926042229f3f6ff82bf41baf14af8b5b1daebbda7afb6535682dcad1f5
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Mapping, Sequence

RUST_SOURCE_PATH = "src/validation/rules.rs"
RUST_SOURCE_SHA256 = "7bc495926042229f3f6ff82bf41baf14af8b5b1daebbda7afb6535682dcad1f5"
PORT_STATUS = "mechanical_python_mirror"


class RustPortPending(NotImplementedError):
    """Raised when a Rust implementation body still needs a semantic Python port."""

    pass


@dataclass(frozen=True)
class RustDeclaration:
    kind: str
    name: str
    detail: Mapping[str, Any] = field(default_factory=dict)


class ValidationRuleId(Enum):
    YamlMustParse = "YamlMustParse"
    NoActionFactEnvelope = "NoActionFactEnvelope"
    NoOperatorFactEnvelope = "NoOperatorFactEnvelope"
    NonCertifierContractsEmitEvidenceNotCertificates = (
        "NonCertifierContractsEmitEvidenceNotCertificates"
    )
    CandidatesDefaultToEvidenceOnly = "CandidatesDefaultToEvidenceOnly"
    CheckedOutputsRequireBoundaryForFactOnly = (
        "CheckedOutputsRequireBoundaryForFactOnly"
    )
    ActionLicenseOnlyFromLicensingBoundary = "ActionLicenseOnlyFromLicensingBoundary"
    StateTransitionOnlyFromEngine = "StateTransitionOnlyFromEngine"
    EngineExecutesOnlyLicensedTransitions = "EngineExecutesOnlyLicensedTransitions"
    PrimaryOutputFamilyMustBeCanonical = "PrimaryOutputFamilyMustBeCanonical"
    ReferencedOutputFamiliesMustBeCanonical = "ReferencedOutputFamiliesMustBeCanonical"
    DomainSpecificOutputKindsMustUseDomainOutputKind = (
        "DomainSpecificOutputKindsMustUseDomainOutputKind"
    )
    NonCertifierContractsMustNotEmitCertificateNamedStructs = (
        "NonCertifierContractsMustNotEmitCertificateNamedStructs"
    )
    CandidatesMustNotEmitRequiresEvaluatorByDefault = (
        "CandidatesMustNotEmitRequiresEvaluatorByDefault"
    )
    CompositionLawsMustBeConditionalUnlessExplicitRewriteLaw = (
        "CompositionLawsMustBeConditionalUnlessExplicitRewriteLaw"
    )
    ConstructorMustNotEmitValidationCertificateDirectly = (
        "ConstructorMustNotEmitValidationCertificateDirectly"
    )
    EncodingEvidenceIsAllowedEncodingCertificateIsForbidden = (
        "EncodingEvidenceIsAllowedEncodingCertificateIsForbidden"
    )
    EvaluatorOutputsDecisionEnvelope = "EvaluatorOutputsDecisionEnvelope"
    PolicyOutputsDecisionEnvelope = "PolicyOutputsDecisionEnvelope"
    AuthInterfaceOutputsDecisionEnvelope = "AuthInterfaceOutputsDecisionEnvelope"
    TerminalMapperMustNotReferenceActionLicenseWhenLicensingForbidden = (
        "TerminalMapperMustNotReferenceActionLicenseWhenLicensingForbidden"
    )
    ValidatorOutputsEvidenceOnlyUntilChecked = (
        "ValidatorOutputsEvidenceOnlyUntilChecked"
    )
    NoLocalAuthorityEffectEnums = "NoLocalAuthorityEffectEnums"
    NoLocalArtifactFamilyEnums = "NoLocalArtifactFamilyEnums"
    DefaultUncheckedOutputsToEvidenceOnly = "DefaultUncheckedOutputsToEvidenceOnly"
    CheckedFactRequiresCertificateOrReplayBoundary = (
        "CheckedFactRequiresCertificateOrReplayBoundary"
    )
    ForbidSelfDeclaredEffectClass = "ForbidSelfDeclaredEffectClass"
    CompositionRequiresRewriteLawOrCertificate = (
        "CompositionRequiresRewriteLawOrCertificate"
    )
    TerminalMapperOutputsDecisionEnvelope = "TerminalMapperOutputsDecisionEnvelope"
    CheckedValidationReportFactOnlyRequiresDeclaredCheckBoundary = (
        "CheckedValidationReportFactOnlyRequiresDeclaredCheckBoundary"
    )
    UncheckedEvidenceDefaultsToEvidenceOnly = "UncheckedEvidenceDefaultsToEvidenceOnly"
    CheckedFactRequiresDeclaredBoundary = "CheckedFactRequiresDeclaredBoundary"
    CertificateAuthorityMustNotExceedEvidence = (
        "CertificateAuthorityMustNotExceedEvidence"
    )
    WitnessDoesNotVerifyItself = "WitnessDoesNotVerifyItself"
    ReplayDoesNotRepairOrExecute = "ReplayDoesNotRepairOrExecute"
    TraceRecordsAndControlsNothing = "TraceRecordsAndControlsNothing"
    MeasurementValuesAreNotFactsByExistence = "MeasurementValuesAreNotFactsByExistence"
    ObservableDoesNotEmitCanonicalCohomologicalMeasurements = (
        "ObservableDoesNotEmitCanonicalCohomologicalMeasurements"
    )
    CheckedPacketFactOnlyRequiresDeclaredCheckBoundary = (
        "CheckedPacketFactOnlyRequiresDeclaredCheckBoundary"
    )
    CheckedPacketMustReferenceEvidencePacket = (
        "CheckedPacketMustReferenceEvidencePacket"
    )
    CheckedPacketMustReferenceCheckerOrVerifier = (
        "CheckedPacketMustReferenceCheckerOrVerifier"
    )
    CheckedPacketMustNotPromoteUncheckedEvidence = (
        "CheckedPacketMustNotPromoteUncheckedEvidence"
    )


@dataclass
class ValidationRuleResult:
    fields: Mapping[str, Any] = field(default_factory=dict)


def all_rules_passed(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::all_rules_passed"
    )


def check_action_license_only_from_licensing_boundary(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_action_license_only_from_licensing_boundary"
    )


def check_all_component_rules(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_all_component_rules"
    )


def check_candidate_authority_effect(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_candidate_authority_effect"
    )


def check_certificate_authority_not_exceeds_evidence(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_certificate_authority_not_exceeds_evidence"
    )


def check_checked_packet_references_checker(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_checked_packet_references_checker"
    )


def check_checked_packet_references_evidence(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_checked_packet_references_evidence"
    )


def check_default_unchecked_outputs_to_evidence_only(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_default_unchecked_outputs_to_evidence_only"
    )


def check_no_action_fact_envelope(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_no_action_fact_envelope"
    )


def check_no_operator_fact_envelope(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_no_operator_fact_envelope"
    )


def check_state_transition_only_from_engine(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_state_transition_only_from_engine"
    )


def check_validator_outputs_evidence_only_until_checked(
    *args: Any, **kwargs: Any
) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_validator_outputs_evidence_only_until_checked"
    )


def check_witness_does_not_verify_itself(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::check_witness_does_not_verify_itself"
    )


def fail(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::fail"
    )


def failed_rules(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::failed_rules"
    )


def rust_fn_pass(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::pass"
    )


def test_action_license_only_from_licensing_boundary(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::test_action_license_only_from_licensing_boundary"
    )


def test_candidate_authority_effect_evidence_only(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::test_candidate_authority_effect_evidence_only"
    )


def test_candidate_authority_effect_fact_only_fails(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::test_candidate_authority_effect_fact_only_fails"
    )


def test_certificate_authority_not_exceeds_evidence(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::test_certificate_authority_not_exceeds_evidence"
    )


def test_no_action_fact_envelope(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::test_no_action_fact_envelope"
    )


def test_state_transition_only_from_engine(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::test_state_transition_only_from_engine"
    )


def test_witness_does_not_verify_itself(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/rules.rs::test_witness_does_not_verify_itself"
    )


RUST_DECLARATIONS = [
    {
        "kind": "enum",
        "name": "ValidationRuleId",
        "detail": {
            "variants": [
                "YamlMustParse",
                "NoActionFactEnvelope",
                "NoOperatorFactEnvelope",
                "NonCertifierContractsEmitEvidenceNotCertificates",
                "CandidatesDefaultToEvidenceOnly",
                "CheckedOutputsRequireBoundaryForFactOnly",
                "ActionLicenseOnlyFromLicensingBoundary",
                "StateTransitionOnlyFromEngine",
                "EngineExecutesOnlyLicensedTransitions",
                "PrimaryOutputFamilyMustBeCanonical",
                "ReferencedOutputFamiliesMustBeCanonical",
                "DomainSpecificOutputKindsMustUseDomainOutputKind",
                "NonCertifierContractsMustNotEmitCertificateNamedStructs",
                "CandidatesMustNotEmitRequiresEvaluatorByDefault",
                "CompositionLawsMustBeConditionalUnlessExplicitRewriteLaw",
                "ConstructorMustNotEmitValidationCertificateDirectly",
                "EncodingEvidenceIsAllowedEncodingCertificateIsForbidden",
                "EvaluatorOutputsDecisionEnvelope",
                "PolicyOutputsDecisionEnvelope",
                "AuthInterfaceOutputsDecisionEnvelope",
                "TerminalMapperMustNotReferenceActionLicenseWhenLicensingForbidden",
                "ValidatorOutputsEvidenceOnlyUntilChecked",
                "NoLocalAuthorityEffectEnums",
                "NoLocalArtifactFamilyEnums",
                "DefaultUncheckedOutputsToEvidenceOnly",
                "CheckedFactRequiresCertificateOrReplayBoundary",
                "ForbidSelfDeclaredEffectClass",
                "CompositionRequiresRewriteLawOrCertificate",
                "TerminalMapperOutputsDecisionEnvelope",
                "CheckedValidationReportFactOnlyRequiresDeclaredCheckBoundary",
                "UncheckedEvidenceDefaultsToEvidenceOnly",
                "CheckedFactRequiresDeclaredBoundary",
                "CertificateAuthorityMustNotExceedEvidence",
                "WitnessDoesNotVerifyItself",
                "ReplayDoesNotRepairOrExecute",
                "TraceRecordsAndControlsNothing",
                "MeasurementValuesAreNotFactsByExistence",
                "ObservableDoesNotEmitCanonicalCohomologicalMeasurements",
                "CheckedPacketFactOnlyRequiresDeclaredCheckBoundary",
                "CheckedPacketMustReferenceEvidencePacket",
                "CheckedPacketMustReferenceCheckerOrVerifier",
                "CheckedPacketMustNotPromoteUncheckedEvidence",
            ]
        },
    },
    {"kind": "struct", "name": "ValidationRuleResult", "detail": {}},
    {"kind": "function", "name": "all_rules_passed", "detail": {}},
    {
        "kind": "function",
        "name": "check_action_license_only_from_licensing_boundary",
        "detail": {},
    },
    {"kind": "function", "name": "check_all_component_rules", "detail": {}},
    {"kind": "function", "name": "check_candidate_authority_effect", "detail": {}},
    {
        "kind": "function",
        "name": "check_certificate_authority_not_exceeds_evidence",
        "detail": {},
    },
    {
        "kind": "function",
        "name": "check_checked_packet_references_checker",
        "detail": {},
    },
    {
        "kind": "function",
        "name": "check_checked_packet_references_evidence",
        "detail": {},
    },
    {
        "kind": "function",
        "name": "check_default_unchecked_outputs_to_evidence_only",
        "detail": {},
    },
    {"kind": "function", "name": "check_no_action_fact_envelope", "detail": {}},
    {"kind": "function", "name": "check_no_operator_fact_envelope", "detail": {}},
    {
        "kind": "function",
        "name": "check_state_transition_only_from_engine",
        "detail": {},
    },
    {
        "kind": "function",
        "name": "check_validator_outputs_evidence_only_until_checked",
        "detail": {},
    },
    {"kind": "function", "name": "check_witness_does_not_verify_itself", "detail": {}},
    {"kind": "function", "name": "fail", "detail": {}},
    {"kind": "function", "name": "failed_rules", "detail": {}},
    {"kind": "function", "name": "pass", "detail": {}},
    {
        "kind": "function",
        "name": "test_action_license_only_from_licensing_boundary",
        "detail": {},
    },
    {
        "kind": "function",
        "name": "test_candidate_authority_effect_evidence_only",
        "detail": {},
    },
    {
        "kind": "function",
        "name": "test_candidate_authority_effect_fact_only_fails",
        "detail": {},
    },
    {
        "kind": "function",
        "name": "test_certificate_authority_not_exceeds_evidence",
        "detail": {},
    },
    {"kind": "function", "name": "test_no_action_fact_envelope", "detail": {}},
    {
        "kind": "function",
        "name": "test_state_transition_only_from_engine",
        "detail": {},
    },
    {"kind": "function", "name": "test_witness_does_not_verify_itself", "detail": {}},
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
# Rust source: omega_engine/crates/omega_contracts/src/validation/rules.rs
# Rust sha256: 7bc495926042229f3f6ff82bf41baf14af8b5b1daebbda7afb6535682dcad1f5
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


def _rust_keyword_pass(*args: Any, **kwargs: Any) -> Any:
    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_contracts/src/validation/rules.rs::pass"
    )


globals()["pass"] = _rust_keyword_pass


# END GENERATED RUST SURFACE
