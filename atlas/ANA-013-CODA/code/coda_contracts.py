"""Every CODA contract and rule specification, as Pydantic v2 models.

This one module replaces the YAML contracts, their generated Python twins and the
``coda_*_rules.yaml`` files that used to sit in ``ANA-013-CODA/docs``. Edit the
data here; there is no second copy to keep in step.

AuthorityEffect: None. These records are descriptive. Nothing here enforces a
Rust shape at compile time: the ``omega_symbol_game`` build script reads its
packet contracts from ``omega_engine_governance``, not from this module.
"""

from __future__ import annotations

from typing import Any, Literal

from pydantic import BaseModel, ConfigDict


class _Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class RustBinding(_Record):
    crate: str
    module: str
    file: str | None = None
    symbols: list[str] | None = None


class RustStateContract(_Record):
    """An ``omega.contract.v1`` contract over one Rust file."""

    schema_version: Literal["omega.contract.v1"] = "omega.contract.v1"
    kind: Literal["rust_file_contract"] = "rust_file_contract"
    contract_id: str
    title: str
    status: str
    crate: str
    file: str
    module: str
    authority_effect: str
    evidence_ceiling: str
    rust_binding: RustBinding
    symbols: list[str]
    owns: list[str]
    relationships: dict[str, list[str]]
    does_not_own: list[str]


class RustFileContract(_Record):
    """An ``omega.file_contract.v1`` contract over one Rust file."""

    schema_version: Literal["omega.file_contract.v1"] = "omega.file_contract.v1"
    kind: Literal["rust_file_contract"] = "rust_file_contract"
    contract_id: str
    title: str
    status: str
    crate: str
    file: str
    role: str
    authority_effect: str
    evidence_ceiling: str
    customer_claim_allowed: bool
    runtime_enforcement: bool
    owns: list[str]
    does_not_own: list[str]
    may_call: list[str]
    must_not: list[str]
    exactness: dict[str, Any]
    forbidden_substrings: list[str]
    required_substrings: list[str]
    required_tests: list[str]
    lean_obligations: list[str]


class ExecutionContract(_Record):
    schema_version: Literal["omega.contract.v1"] = "omega.contract.v1"
    kind: Literal["execution_contract"] = "execution_contract"
    contract_id: str
    title: str
    status: str
    layer: str
    role: str
    descriptor: dict[str, Any]
    rust_binding: RustBinding


class PacketContract(_Record):
    """An ``omega.contract.v2`` packet shape. ``structure`` names the Rust type."""

    schema_version: Literal["omega.contract.v2"] = "omega.contract.v2"
    kind: Literal["packet_contract"] = "packet_contract"
    contract_id: str
    title: str
    status: str
    layer: str
    role: str
    council_owner: str
    descriptor: dict[str, Any]
    doctrine: dict[str, Any]
    structure: dict[str, Any]


class EnforcementRule(_Record):
    id: str
    name: str
    statement: str


class ClaimDiscipline(_Record):
    supports: str
    does_not_support: str
    narrowest_defensible_claim: str
    next_test_needed: str


class RuleSpec(_Record):
    paper_identity: str
    legacy_file_identity: str
    canonical_version: str
    authority_effect: str
    layer: str
    primitives: dict[str, Any]
    equations: dict[str, dict[str, str]]  # keys vary by equation
    enforcement_rules: list[EnforcementRule]
    claim_discipline: ClaimDiscipline


RUST_STATE_CONTRACTS: tuple[RustStateContract, ...] = (
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda1_classifier:v1.0.0",
        title="Finite CODA-1 sliding-window classification and replay receipts.  The classifier is intentionally bounded to admitted...",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda1_classifier.rs",
        module="coda1_classifier",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda1_classifier",
            "file": "crates_rs/omega_state/src/coda1_classifier.rs",
        },
        symbols=[
            "SourceHashV1",
            "Coda1BudgetsV1",
            "RetainedCarrierV1",
            "RationalV1",
            "integer",
            "RationalMatrixV1",
            "DeclaredCochainWindowV1",
            "NoRuleReasonV1",
            "NoRuleDispositionV1",
            "UnavailableRuleV1",
            "WindowRuleV1",
            "Coda1PacketV1",
            "validate",
            "Coda1AdmissionV1",
            "Coda1RouteV1",
            "DiagnosticSupportV1",
            "Coda1ClassificationV1",
            "Coda1RouteStatusRowV1",
            "coda1_route_status_matrix_v1",
            "Coda1ProducerReceiptV1",
            "Coda1EvaluationReceiptV1",
            "Coda1AuthorityWitnessAttestationV1",
            "Coda1ReplayReceiptV1",
            "Coda1HumanDecisionV1",
            "Coda1TerminalReceiptV1",
            "Coda1ReceiptBundleV1",
            "Coda1ExecutionV1",
            "classify_coda1_v1",
            "execute_and_evaluate_coda1_v1",
            "evaluate_coda1_v1",
        ],
        owns=[
            "source_hash_v1",
            "coda1_budgets_v1",
            "retained_carrier_v1",
            "rational_v1",
            "integer",
            "rational_matrix_v1",
            "declared_cochain_window_v1",
            "no_rule_reason_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda2_degree_shift:v1.0.0",
        title="Bounded CODA-2 degree-label transport for admitted CODA-1 windows.  This module proves an executable bijection only f...",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda2_degree_shift.rs",
        module="coda2_degree_shift",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda2_degree_shift",
            "file": "crates_rs/omega_state/src/coda2_degree_shift.rs",
        },
        symbols=[
            "DegreeShiftV1",
            "validate",
            "original_degrees",
            "to_original",
            "to_local",
            "witness",
            "DegreeBijectionWitnessV1",
            "Coda2PacketV1",
            "Coda2AdmissionV1",
            "Coda2ClassificationV1",
            "Coda2ProducerReceiptV1",
            "Coda2EvaluationReceiptV1",
            "Coda2AuthorityWitnessAttestationV1",
            "Coda2ReplayReceiptV1",
            "Coda2TerminalReceiptV1",
            "Coda2ReceiptBundleV1",
            "Coda2ExecutionV1",
            "classify_coda2_v1",
            "execute_and_evaluate_coda2_v1",
            "evaluate_coda2_v1",
            "coda2_sha256_json_v1",
            "coda2_packet_sha256_v1",
            "coda2_observer_sha256_v1",
            "Coda2Error",
        ],
        owns=[
            "degree_shift_v1",
            "validate",
            "original_degrees",
            "to_original",
            "to_local",
            "witness",
            "degree_bijection_witness_v1",
            "coda2_packet_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda3_lift_license:v1.0.0",
        title="Bounded CODA-3 lift-trigger and license-candidate verification.  A DDA carrier change is only a structural trigger. T...",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda3_lift_license.rs",
        module="coda3_lift_license",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda3_lift_license",
            "file": "crates_rs/omega_state/src/coda3_lift_license.rs",
        },
        symbols=[
            "Coda3PacketV1",
            "validate",
            "Coda3AdmissionV1",
            "Coda3SurvivorRouteV1",
            "Coda3ClassificationV1",
            "Coda3ProducerReceiptV1",
            "Coda3EvaluationReceiptV1",
            "Coda3AuthorityWitnessV1",
            "Coda3ReplayReceiptV1",
            "Coda3TerminalReceiptV1",
            "Coda3ReceiptBundleV1",
            "Coda3ExecutionV1",
            "evaluate_coda3_lift_candidate_v1",
            "independently_evaluate_claimed_coda3_v1",
            "coda3_observer_sha256_v1",
            "coda3_packet_sha256_v1",
            "coda3_sha256_json_v1",
            "Coda3Error",
        ],
        owns=[
            "coda3_packet_v1",
            "validate",
            "coda3_admission_v1",
            "coda3_survivor_route_v1",
            "coda3_classification_v1",
            "coda3_producer_receipt_v1",
            "coda3_evaluation_receipt_v1",
            "coda3_authority_witness_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda4_transition_coverage:v1.0.0",
        title="Bounded S06-002 / CODA-4 typed DDA transition coverage.  The existing DDA alphabet names the eight lawful operation c...",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda4_transition_coverage.rs",
        module="coda4_transition_coverage",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda4_transition_coverage",
            "file": "crates_rs/omega_state/src/coda4_transition_coverage.rs",
        },
        symbols=[
            "FrozenCoda4SourceV1",
            "Coda4ArtifactBindingV1",
            "Coda4BudgetsV1",
            "FrozenCoda4ObserverV1",
            "RegisteredTransitionModeV1",
            "RegisteredTransitionClassV1",
            "BinaryMapSpecV1",
            "CochainStateSpecV1",
            "Coda4TransitionCoveragePacketV1",
            "TransitionOutcomeV1",
            "TransitionExecutionReceiptV1",
            "UnknownTransitionRefusalV1",
            "Coda4TransitionCoverageReceiptV1",
            "Coda4StateClassV1",
            "VerifiedOutcomeKindV1",
            "TransitionVerificationEvidenceV1",
            "Coda4TransitionCoverageVerificationV1",
            "Coda4ArtifactBytesV1",
            "Coda4CoverageError",
            "terminal_route",
            "canonical_s06_002_packet_v1",
            "canonical_s06_002_receipt_v1",
            "verify_coda4_transition_coverage_v1",
            "coda4_packet_sha256_v1",
            "coda4_receipt_sha256_v1",
            "coda4_verification_sha256_v1",
            "coda4_observer_sha256_v1",
            "coda4_state_sha256_v1",
            "canonical_json_line_v1",
            "parse_coda4_packet_canonical_v1",
        ],
        owns=[
            "frozen_coda4_source_v1",
            "coda4_artifact_binding_v1",
            "coda4_budgets_v1",
            "frozen_coda4_observer_v1",
            "registered_transition_mode_v1",
            "registered_transition_class_v1",
            "binary_map_spec_v1",
            "cochain_state_spec_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda6_defect_terminalization:v1.0.0",
        title="Coda6 Defect Terminalization Module",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda6_defect_terminalization.rs",
        module="coda6_defect_terminalization",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda6_defect_terminalization",
            "file": "crates_rs/omega_state/src/coda6_defect_terminalization.rs",
        },
        symbols=[
            "Coda6ArtifactBytesV1",
            "FrozenCoda6SourceV1",
            "Coda6ArtifactBindingV1",
            "Coda6BudgetsV1",
            "FrozenCoda6ObserverV1",
            "SurvivorRouteV1",
            "DiagnosticRuleV1",
            "Coda6SubclaimSpecV1",
            "Coda6DefectSpecV1",
            "AggregationTruthRowV1",
            "Coda6DefectTerminalizationPacketV1",
            "DiagnosticEvidenceV1",
            "Coda6DiagnosticOutcomeV1",
            "Coda6SubclaimDiagnosticV1",
            "Coda6DefectDiagnosticV1",
            "Coda6ResidualLedgerEntryV1",
            "Coda6DefectTerminalizationReceiptV1",
            "Coda6DefectVerificationEvidenceV1",
            "Coda6DefectTerminalizationVerificationV1",
            "Coda6Error",
            "terminal_route",
            "canonical_s06_003_packet_v1",
            "canonical_s06_003_receipt_v1",
            "classify_coda6_diagnostic_v1",
            "aggregate_coda6_terminals_v1",
            "verify_coda6_defect_terminalization_v1",
            "coda6_packet_sha256_v1",
            "coda6_receipt_sha256_v1",
            "coda6_verification_sha256_v1",
            "coda6_observer_sha256_v1",
        ],
        owns=[
            "coda6_artifact_bytes_v1",
            "frozen_coda6_source_v1",
            "coda6_artifact_binding_v1",
            "coda6_budgets_v1",
            "frozen_coda6_observer_v1",
            "survivor_route_v1",
            "diagnostic_rule_v1",
            "coda6_subclaim_spec_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda7_migration_bundle:v1.0.0",
        title="Finite CODA-7 migration-bundle preservation for S03-002.  The carrier is deliberately closed: three heterogeneous mem...",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda7_migration_bundle.rs",
        module="coda7_migration_bundle",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda7_migration_bundle",
            "file": "crates_rs/omega_state/src/coda7_migration_bundle.rs",
        },
        symbols=[
            "Coda7ArtifactMapV1",
            "FrozenCoda7SourceV1",
            "Coda7ReplayArtifactsV1",
            "Coda7ArtifactBindingV1",
            "FrozenCoda7ObserverV1",
            "Coda7ArtifactKindV1",
            "Coda7MigrationOperationV1",
            "Coda7MemberStorageV1",
            "Coda7PathPairV1",
            "Coda7PathPolicyV1",
            "Coda7MemberSpecV1",
            "Coda7BudgetsV1",
            "Coda7MigrationPacketV1",
            "Coda7MemberReceiptV1",
            "Coda7SurvivorRouteV1",
            "Coda7ResidualLedgerEntryV1",
            "Coda7MigrationReceiptV1",
            "Coda7MemberVerificationV1",
            "Coda7MigrationVerificationV1",
            "Coda7Error",
            "terminal_route",
            "canonical_s03_002_source_manifest_v1",
            "canonical_s03_002_packet_v1",
            "canonical_s03_002_receipt_v1",
            "canonical_s03_002_replay_artifacts_v1",
            "canonical_s03_002_verification_v1",
            "validate_coda7_packet_v1",
            "verify_coda7_migration_bundle_v1",
            "coda7_packet_sha256_v1",
            "coda7_receipt_sha256_v1",
        ],
        owns=[
            "coda7_artifact_map_v1",
            "frozen_coda7_source_v1",
            "coda7_replay_artifacts_v1",
            "coda7_artifact_binding_v1",
            "frozen_coda7_observer_v1",
            "coda7_artifact_kind_v1",
            "coda7_migration_operation_v1",
            "coda7_member_storage_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda8_import_oracle_firewall:v1.0.0",
        title="Bounded S06-004 / CODA-8 import and oracle firewall.  This verifier freezes the two concrete external-evidence doors ...",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda8_import_oracle_firewall.rs",
        module="coda8_import_oracle_firewall",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda8_import_oracle_firewall",
            "file": "crates_rs/omega_state/src/coda8_import_oracle_firewall.rs",
        },
        symbols=[
            "Coda8ArtifactBytesV1",
            "FrozenCoda8SourceV1",
            "Coda8ArtifactBindingV1",
            "Coda8BudgetsV1",
            "FrozenCoda8ObserverV1",
            "ImportInterfaceKindV1",
            "ImportInterfaceDispositionV1",
            "RegisteredImportInterfaceV1",
            "OracleSourcePolicyV1",
            "ExternalEvidenceRequestSpecV1",
            "DdaTraceSnapshotV1",
            "Coda8ImportOraclePacketV1",
            "InterfaceFirewallReceiptV1",
            "ExternalEvidenceReceiptV1",
            "Coda8ResidualLedgerEntryV1",
            "Coda8ImportOracleReceiptV1",
            "Coda8ImportOracleVerificationV1",
            "Coda8Error",
            "terminal_route",
            "canonical_s06_004_packet_v1",
            "canonical_s06_004_receipt_v1",
            "replay_coda8_oracle_monotonicity_v1",
            "verify_coda8_import_oracle_firewall_v1",
            "coda8_packet_sha256_v1",
            "coda8_receipt_sha256_v1",
            "coda8_verification_sha256_v1",
            "coda8_observer_sha256_v1",
            "canonical_coda8_json_line_v1",
            "parse_coda8_packet_canonical_v1",
            "parse_coda8_receipt_canonical_v1",
        ],
        owns=[
            "coda8_artifact_bytes_v1",
            "frozen_coda8_source_v1",
            "coda8_artifact_binding_v1",
            "coda8_budgets_v1",
            "frozen_coda8_observer_v1",
            "import_interface_kind_v1",
            "import_interface_disposition_v1",
            "registered_import_interface_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda_corpus_migration:v1.0.0",
        title="S07-006 frozen plan for the CODA paper-corpus relocation.",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda_corpus_migration.rs",
        module="coda_corpus_migration",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda_corpus_migration",
            "file": "crates_rs/omega_state/src/coda_corpus_migration.rs",
        },
        symbols=[
            "CodaCorpusMigrationPacketV1",
            "CodaCorpusMigrationObservationV1",
            "CodaCorpusMigrationVerificationV1",
            "CodaCorpusMigrationError",
            "validate",
            "coda_corpus_migration_packet_sha256_v1",
            "verify_coda_corpus_migration_v1",
        ],
        owns=[
            "coda_corpus_migration_packet_v1",
            "coda_corpus_migration_observation_v1",
            "coda_corpus_migration_verification_v1",
            "coda_corpus_migration_error",
            "validate",
            "coda_corpus_migration_packet_sha256_v1",
            "verify_coda_corpus_migration_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda_foundations_registry:v1.0.0",
        title="S07-002 G11 foundations target registry.  The v1 registry accounts for PL-CODA-1 through PL-CODA-20 and admits only P...",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda_foundations_registry.rs",
        module="coda_foundations_registry",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda_foundations_registry",
            "file": "crates_rs/omega_state/src/coda_foundations_registry.rs",
        },
        symbols=[
            "PlCodaRowIdV1",
            "to_coda_id",
            "G11WorkKindV1",
            "G11MechanizationStatusV1",
            "G11SurvivorRouteV1",
            "G11FoundationsRowV1",
            "G11FoundationsPacketV1",
            "G11FoundationsObservationV1",
            "G11FoundationsVerificationV1",
            "G11FoundationsError",
            "canonical_g11_foundations_registry_v1",
            "validate",
            "validate_g11_foundations_registry_v1",
            "g11_foundations_registry_sha256_v1",
            "g11_foundations_packet_sha256_v1",
            "verify_g11_foundations_v1",
        ],
        owns=[
            "pl_coda_row_id_v1",
            "to_coda_id",
            "g11_work_kind_v1",
            "g11_mechanization_status_v1",
            "g11_survivor_route_v1",
            "g11_foundations_row_v1",
            "g11_foundations_packet_v1",
            "g11_foundations_observation_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda_gtla_protocol:v1.0.0",
        title="Canonical structural CODA/CODA_GTLA execution protocol.  This module validates protocol shape, legacy-field compilati...",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda_gtla_protocol.rs",
        module="coda_gtla_protocol",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda_gtla_protocol",
            "file": "crates_rs/omega_state/src/coda_gtla_protocol.rs",
        },
        symbols=[
            "CodaGtlaStage",
            "CodaTerminal",
            "CochainRealizationKind",
            "FrozenObserverContextV1",
            "validate",
            "LegacyPacketFieldV1",
            "CompileContextFieldV1",
            "ProtocolSourceV1",
            "LegacyLiftV1",
            "LegacyDdaExecutionV1",
            "LegacyPacketV1",
            "LegacyCompileContextV1",
            "CompiledStageV1",
            "CompiledProtocolV1",
            "stage",
            "LegacyAdapterLimitationV1",
            "StageSourceReceiptV1",
            "LegacyCompileReceiptV1",
            "LegacyCompileOutputV1",
            "compile_legacy_packet_v1",
            "ProtocolSchemaReceiptV1",
            "protocol_schema_receipt_v1",
            "ProtocolStateV1",
            "TransitionProposalV1",
            "preserving",
            "TransitionReceiptV1",
            "ProtocolTraceV1",
            "ProtocolMachineV1",
            "new",
            "state",
        ],
        owns=[
            "coda_gtla_stage",
            "coda_terminal",
            "cochain_realization_kind",
            "frozen_observer_context_v1",
            "validate",
            "legacy_packet_field_v1",
            "compile_context_field_v1",
            "protocol_source_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda_gtla_run_receipt:v1.0.0",
        title="Bounded S06-001 CODA/CODA_GTLA run-receipt DAG verifier.  This module is a finite behavior baseline for the conductor...",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda_gtla_run_receipt.rs",
        module="coda_gtla_run_receipt",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda_gtla_run_receipt",
            "file": "crates_rs/omega_state/src/coda_gtla_run_receipt.rs",
        },
        symbols=[
            "FrozenRunSourceV1",
            "RunArtifactBindingV1",
            "RunBudgetsV1",
            "FrozenRunObserverV1",
            "CodaGtlaRunPacketV1",
            "RunStepOutcomeV1",
            "DdaTransitionReceiptV1",
            "ExternalImportV1",
            "RunReceiptKindV1",
            "RunReceiptParentV1",
            "DefectDispositionV1",
            "RunReceiptPayloadV1",
            "kind",
            "RunReceiptNodeMaterialV1",
            "RunReceiptNodeV1",
            "CodaGtlaRunReceiptV1",
            "CanonicalRunRenderV1",
            "CodaGtlaRunVerificationV1",
            "RunArtifactBytesV1",
            "canonical_s06_001_packet_v1",
            "canonical_s06_001_render_v1",
            "canonical_s06_001_render_bytes_v1",
            "canonical_s06_001_run_receipt_v1",
            "run_packet_canonical_bytes_v1",
            "run_packet_sha256_v1",
            "run_receipt_sha256_v1",
            "run_verification_sha256_v1",
            "run_receipt_node_sha256_v1",
            "run_observer_sha256_v1",
            "parse_run_packet_canonical_v1",
        ],
        owns=[
            "frozen_run_source_v1",
            "run_artifact_binding_v1",
            "run_budgets_v1",
            "frozen_run_observer_v1",
            "coda_gtla_run_packet_v1",
            "run_step_outcome_v1",
            "dda_transition_receipt_v1",
            "external_import_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
    RustStateContract(
        contract_id="urn:omega:rust:omega_state:coda_gtla_t26_glue:v1.0.0",
        title="S07-003 exact CODA_GTLA-T26 hypothesis accounting.  The admitted attempt does not construct authorized glue. It prove...",
        status="active",
        crate="omega_state",
        file="crates_rs/omega_state/src/coda_gtla_t26_glue.rs",
        module="coda_gtla_t26_glue",
        authority_effect="none",
        evidence_ceiling="LocalReplay",
        rust_binding={
            "crate": "omega_state",
            "module": "coda_gtla_t26_glue",
            "file": "crates_rs/omega_state/src/coda_gtla_t26_glue.rs",
        },
        symbols=[
            "T26HypothesisIdV1",
            "T26HypothesisDispositionV1",
            "T26HypothesisRowV1",
            "T26DependentIdV1",
            "T26DependentRowV1",
            "T26GluePacketV1",
            "T26GlueObservationV1",
            "T26GlueVerificationV1",
            "T26GlueError",
            "canonical_t26_hypotheses_v1",
            "canonical_t26_dependents_v1",
            "validate",
            "t26_hypothesis_registry_sha256_v1",
            "t26_glue_packet_sha256_v1",
            "verify_t26_glue_v1",
        ],
        owns=[
            "t26_hypothesis_id_v1",
            "t26_hypothesis_disposition_v1",
            "t26_hypothesis_row_v1",
            "t26_dependent_id_v1",
            "t26_dependent_row_v1",
            "t26_glue_packet_v1",
            "t26_glue_observation_v1",
            "t26_glue_verification_v1",
        ],
        relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        does_not_own=["authority_promotion", "unscoped_claims"],
    ),
)


RUST_FILE_CONTRACTS: tuple[RustFileContract, ...] = (
    RustFileContract(
        contract_id="urn:omega:rust:omega_q:admission:v0.2.0",
        title="QAdmissionFirewall",
        status="active",
        crate="omega_wdp",
        file="crates_rs/omega_wdp/src/coda/q/admission.rs",
        role="q_admission_firewall",
        authority_effect="fact_only",
        evidence_ceiling="ShapeOnly",
        customer_claim_allowed=False,
        runtime_enforcement=True,
        owns=["CandidateKind", "QAdmissionRequest", "QAdmissionGate", "AdmissionDecision"],
        does_not_own=[
            "finite witness construction",
            "continuum convergence proof",
            "authority minting",
            "terminal certification",
        ],
        may_call=[
            "omega_q::continuum::ContinuumDebt",
            "omega_q::packet::QPacket",
            "omega_types::q_continuum::QContinuumLedger",
        ],
        must_not=[
            "admit QHeld with incomplete admission debt",
            "treat a packet terminal request as witness support",
            "certify continuum convergence",
            "derive quantum mechanics",
            "mint authority",
        ],
        exactness={
            "mode": "not_applicable",
            "exact_constructor_required": False,
            "approximate_modes_allowed": False,
        },
        forbidden_substrings=[
            "CertifiedAuthority::certify",
            "authority_from_outcome_f13",
            "mint_authority(",
            "unsafe",
        ],
        required_substrings=[
            "CandidateKind",
            "QAdmissionRequest",
            "QAdmissionGate",
            "AdmissionDecision",
            "classify_admission",
            "admit_qheld",
            "with_finite_shadow",
            "with_refinement_relation",
            "with_declared_topology",
            "with_convergence_certificate_route",
            "with_descent_trigger",
        ],
        required_tests=[
            "rejects_qheld_without_finite_shadow",
            "rejects_qheld_without_refinement_route",
            "rejects_qheld_without_declared_topology",
            "rejects_qheld_without_convergence_certificate_route",
            "rejects_qheld_without_descent_trigger",
            "packet_cannot_self_declare_terminal_within_scope",
        ],
        lean_obligations=[
            "Paper_Q.qheld_admissible_iff_complete_admission_debt",
            "Paper_Q.missing_finite_shadow_blocks_qheld",
            "Paper_Q.missing_refinement_relation_blocks_qheld",
            "Paper_Q.missing_declared_topology_blocks_qheld",
            "Paper_Q.missing_convergence_certificate_route_blocks_qheld",
            "Paper_Q.missing_descent_trigger_blocks_qheld",
            "Paper_Q.admission_debt_gap_blocks_terminal_within_scope",
            "Paper_Q.terminal_within_scope_requires_witness_support",
        ],
    ),
    RustFileContract(
        contract_id="urn:omega:rust:omega_q:descent:v0.1.0",
        title="Descent",
        status="active",
        crate="omega_wdp",
        file="crates_rs/omega_wdp/src/coda/q/descent.rs",
        role="entrypoint",
        authority_effect="fact_only",
        evidence_ceiling="ShapeOnly",
        customer_claim_allowed=False,
        runtime_enforcement=True,
        owns=["QDescentGate"],
        does_not_own=[],
        may_call=[],
        must_not=[],
        exactness={
            "mode": "not_applicable",
            "exact_constructor_required": False,
            "approximate_modes_allowed": False,
        },
        forbidden_substrings=[],
        required_substrings=["QDescentGate"],
        required_tests=[],
        lean_obligations=[],
    ),
    RustFileContract(
        contract_id="urn:omega:rust:omega_q:ledger:v0.1.0",
        title="Ledger",
        status="active",
        crate="omega_wdp",
        file="crates_rs/omega_wdp/src/coda/q/ledger.rs",
        role="entrypoint",
        authority_effect="none",
        evidence_ceiling="ShapeOnly",
        customer_claim_allowed=False,
        runtime_enforcement=True,
        owns=["QLedger"],
        does_not_own=[],
        may_call=[],
        must_not=[],
        exactness={
            "mode": "not_applicable",
            "exact_constructor_required": False,
            "approximate_modes_allowed": False,
        },
        forbidden_substrings=[],
        required_substrings=["QLedger"],
        required_tests=[],
        lean_obligations=[],
    ),
    RustFileContract(
        contract_id="urn:omega:rust:omega_q:lib:v0.1.0",
        title="Lib",
        status="active",
        crate="omega_wdp",
        file="crates_rs/omega_wdp/src/coda/q/mod.rs",
        role="entrypoint",
        authority_effect="none",
        evidence_ceiling="ShapeOnly",
        customer_claim_allowed=False,
        runtime_enforcement=False,
        owns=[],
        does_not_own=[],
        may_call=[],
        must_not=[],
        exactness={
            "mode": "not_applicable",
            "exact_constructor_required": False,
            "approximate_modes_allowed": False,
        },
        forbidden_substrings=[],
        required_substrings=[],
        required_tests=[],
        lean_obligations=[],
    ),
    RustFileContract(
        contract_id="urn:omega:rust:omega_q:packet:v0.1.0",
        title="Packet",
        status="active",
        crate="omega_wdp",
        file="crates_rs/omega_wdp/src/coda/q/packet.rs",
        role="entrypoint",
        authority_effect="none",
        evidence_ceiling="ShapeOnly",
        customer_claim_allowed=False,
        runtime_enforcement=True,
        owns=["QPacket", "ValidatedQPacket", "QTerminal"],
        does_not_own=[],
        may_call=[],
        must_not=[],
        exactness={
            "mode": "not_applicable",
            "exact_constructor_required": False,
            "approximate_modes_allowed": False,
        },
        forbidden_substrings=[],
        required_substrings=["QPacket", "ValidatedQPacket"],
        required_tests=[],
        lean_obligations=[],
    ),
)


EXECUTION_CONTRACTS: tuple[ExecutionContract, ...] = (
    ExecutionContract(
        contract_id="urn:omega:execution:coda_gtla:v1.0.0",
        title="CODA GTLA Master Normal Form Pipeline",
        status="mathematical_wip",
        layer="06_execution",
        role="Pipeline",
        descriptor={
            "authority_effect": "none",
            "evidence_ceiling": "LocalReplay",
            "runtime_enforcement": False,
            "customer_claim_allowed": False,
            "dependencies": {
                "contracts": ["urn:omega:execution:gtoc_gtla:v1.0.0"],
                "proof_obligations": [],
            },
            "terminals": {"may_emit": [], "may_support": []},
            "refusals": {"may_emit": []},
            "operator_classes": {"may_support": [], "must_not_self_assign": True},
            "capabilities": {
                "forbidden": ["CertificateSigning", "RuntimeMutation"],
                "required": [],
            },
        },
        rust_binding={
            "crate": "omega_pipelines",
            "module": "coda_gtla",
            "symbols": ["PipelineInput", "PipelineOutput", "evaluate_pipeline"],
        },
    ),
)


PACKET_CONTRACTS: tuple[PacketContract, ...] = (
    PacketContract(
        contract_id="urn:omega:packet:symbol_game:coda_evaluate_receipt_v1:v1.0.0",
        title="CODA Evaluate Receipt v1",
        layer="40_packets",
        role="PacketSpecification",
        status="active",
        council_owner="L3_logos_techne",
        descriptor={
            "authority_effect": "None",
            "evidence_ceiling": "LocalReplay",
            "runtime_enforcement": True,
            "clean_architecture_layer": "domain",
            "refusals": {"may_emit": ["FW-UNKNOWN-FIELD", "FW-DUPLICATE-KEY"]},
        },
        doctrine={
            "summary": "CodaEvaluateReceiptV1, the answer of the coda_evaluate runtime action: diagnostic, routing, and authority axes produced by the Master Normal Form pipeline evaluator, bound to the request by input_digest.",
            "invariants": [
                "The shape declared here is the shape in coda.rs, enforced at compile time by an exhaustive destructure.",
                "input_digest is framed SHA-256 over the sorted, whitespace-free request JSON under domain omega.symbol-game.coda-evaluate-request.v1.",
                "Carries three distinct axes: diagnostic, routing, and authority.",
            ],
            "non_roles": ["authority_source", "promotion_granter"],
            "required_negative_capabilities": [
                "no_self_certification",
                "no_implicit_authority_upgrade",
            ],
        },
        structure={
            "rust_crate": "omega_symbol_game",
            "rust_module": "coda",
            "rust_type": "CodaEvaluateReceiptV1",
            "form": "struct",
            "serde": {"deny_unknown_fields": True},
            "fields": [
                {"name": "schema_version"},
                {"name": "input_digest"},
                {"name": "input_id"},
                {"name": "diagnostic"},
                {"name": "routing"},
                {"name": "authority"},
                {"name": "detail"},
                {"name": "authority_effect"},
                {"name": "premise_source"},
            ],
        },
    ),
    PacketContract(
        contract_id="urn:omega:packet:symbol_game:coda_evaluate_request_v1:v1.0.0",
        title="CODA Evaluate Request v1",
        layer="40_packets",
        role="PacketSpecification",
        status="active",
        council_owner="L3_logos_techne",
        descriptor={
            "authority_effect": "None",
            "evidence_ceiling": "LocalReplay",
            "runtime_enforcement": True,
            "clean_architecture_layer": "domain",
            "refusals": {"may_emit": ["FW-UNKNOWN-FIELD", "FW-DUPLICATE-KEY"]},
        },
        doctrine={
            "summary": "CodaEvaluateRequestV1, the request payload for the coda_evaluate runtime action.",
            "invariants": [
                "The shape declared here is the shape in coda.rs, enforced at compile time by an exhaustive destructure.",
                "Denies unknown fields and rejects floats at the wire.",
            ],
            "non_roles": ["authority_source"],
            "required_negative_capabilities": ["no_self_certification"],
        },
        structure={
            "rust_crate": "omega_symbol_game",
            "rust_module": "coda",
            "rust_type": "CodaEvaluateRequestV1",
            "form": "struct",
            "serde": {"deny_unknown_fields": True},
            "fields": [
                {"name": "input_id"},
                {"name": "sieve_non_empty"},
                {"name": "refinement_consistent"},
                {"name": "gluing_succeeded"},
                {"name": "phi1_distance"},
                {"name": "gamma2_distance"},
                {"name": "license_granted"},
                {"name": "budget"},
                {"name": "matrices"},
            ],
        },
    ),
    PacketContract(
        contract_id="urn:omega:packet:symbol_game:coda_verify_request_v1:v1.0.0",
        title="CODA Verify Request v1",
        layer="40_packets",
        role="PacketSpecification",
        status="active",
        council_owner="L3_logos_techne",
        descriptor={
            "authority_effect": "None",
            "evidence_ceiling": "LocalReplay",
            "runtime_enforcement": True,
            "clean_architecture_layer": "domain",
            "refusals": {"may_emit": ["FW-UNKNOWN-FIELD"]},
        },
        doctrine={
            "summary": "CodaVerifyRequestV1, the request payload for the coda_verify runtime action.",
            "invariants": ["AuthorityEffect is strictly None."],
            "non_roles": ["authority_source"],
            "required_negative_capabilities": ["no_self_certification"],
        },
        structure={
            "language": "rust",
            "rust_crate": "omega_symbol_game",
            "rust_module": "coda",
            "rust_type": "CodaVerifyRequestV1",
            "form": "struct",
            "serde": {"deny_unknown_fields": True},
            "fields": [{"name": "request"}, {"name": "receipt"}],
        },
    ),
)


# Pipeline order: Layer 1 (FOC) to Layer 9 (GTLA).
RULE_SPECS: tuple[RuleSpec, ...] = (
    # CODA-FOC Rules Specification
    # General Theory of Finite Obstruction Calculus
    RuleSpec(
        paper_identity="CODA-FOC",
        legacy_file_identity="000_coda_foc.md",
        canonical_version="v1.0",
        authority_effect="None",
        layer="Layer 1 (FOC — Finite Obstruction Calculus)",
        primitives={
            "difference": "Primitive cochain differences C_1",
            "complex": "C_0 -> d_0 -> C_1 -> d_1 -> C_2 with nilpotency d_1 o d_0 = 0",
            "repairs": {
                "stage_1": "M_1 = im(d_0) subseteq C_1",
                "stage_2": "M_2 = im(a_2) subseteq C_2",
            },
            "quotients": {"Q_1": "C_1 / M_1", "Q_2": "C_2 / M_2"},
        },
        equations={
            "stage_1_quotient_norm": {
                "latex": "\\Phi_1([x]) = \\min_f \\|x + d_0 f\\|_{(1, w_1)}",
                "description": "Stage-1 L1 quotient norm measuring unrepairable defect mass",
            },
            "stage_2_quotient_norm": {
                "latex": "\\Gamma_2([d_1 x]) = \\min_u \\|d_1 x + a_2 u\\|_{(1, w_2)}",
                "description": "Stage-2 L1 quotient norm measuring unrepairable boundary tear",
            },
            "lp_dual_witness_theorem": {
                "latex": "\\min_y \\|x + A y\\|_{(1,w)} = \\max_z \\{ z^T x : A^T z = 0, |z_i| \\le w_i \\}",
                "description": "L1 quotient norm equals LP dual witness certificate",
            },
            "diagnostic_trichotomy": {
                "exact_repair": "\\Phi_1([x]) = 0",
                "coherent_residual": "\\Phi_1([x]) > 0 \\land \\Gamma_2([d_1 x]) = 0",
                "nonclosed_defect": "\\Phi_1([x]) > 0 \\land \\Gamma_2([d_1 x]) > 0",
            },
            "additive_composition": {
                "latex": "\\Phi_1([x, x']) = \\Phi_1([x]) + \\Phi_1([x'])",
                "description": "Additive L1 composition under direct sum of cochain complexes",
            },
            "transport_lipschitz_bound": {
                "latex": "\\Phi_1'([T_1 x]) \\le L_1 \\Phi_1([x])",
                "description": "Transport morphism bound under chain map T_1",
            },
        },
        enforcement_rules=[
            {
                "id": "FOC-RULE-001",
                "name": "No Anonymous Repair",
                "statement": "No defect x in C_1 may be claimed repaired without an explicit cochain primitive f in C_0 producing exact boundary d_0 f.",
            },
            {
                "id": "FOC-RULE-002",
                "name": "No Unrecomputed Binding",
                "statement": "Any modification to cochain values or weights requires complete re-computation of dual witnesses and quotient norms.",
            },
            {
                "id": "FOC-RULE-003",
                "name": "Trichotomy Categorization Discipline",
                "statement": "Every cochain defect must be classified into exactly one of ExactRepair, CoherentResidual, or NonclosedDefect.",
            },
            {
                "id": "FOC-RULE-004",
                "name": "Authority Fireward",
                "statement": "Zero residual norm (Phi_1 = 0) is a diagnostic pass only; it does not mint authority.",
            },
        ],
        claim_discipline={
            "supports": "Supports finite L1 quotient norm calculations and dual LP witness bounds in declared finite complexes.",
            "does_not_support": "Does not support authority minting, continuum limit claims, or unpriced operator definitions.",
            "narrowest_defensible_claim": "Calculates exact L1 defect norms and dual linear programming witness certificates over finite cochain complexes.",
            "next_test_needed": "Automated verification of LP dual witness certificates against primal bounds across synthetic test complexes.",
        },
    ),
    # CODA-MUR Rules Specification
    # Certified Representation Transport
    RuleSpec(
        paper_identity="CODA-MUR",
        legacy_file_identity="002_gtmur.md",
        canonical_version="v1.0",
        authority_effect="None",
        layer="Layer 2 (MUR — Multiscale Update Representation)",
        primitives={
            "bicategory": "Reg_chi = (regimes, certified typed morphisms, certified comparisons)",
            "morphism_record": "(F_rep, kind(F), F_bar, chi_F, Loss(F))",
            "morphism_kinds": [
                "embed",
                "quotient",
                "forget",
                "project",
                "approx",
                "lift",
                "refine",
                "reinterpret",
            ],
            "loss_ledger_shape": "Loss(F) = (erased, identified, approximated, unresolved)",
        },
        equations={
            "descent_compatibility_certificate": {
                "latex": "\\chi_F : D_B F \\Rightarrow \\bar{F} D_A",
                "description": "2-cell certifying that representation map F commutes with finite descent up to explicit comparison",
            },
            "transport_discrepancy": {
                "latex": "q_F = D_B F - \\bar{F} D_A",
                "description": "Primitive difference 1-cell representing transport defect",
            },
            "certificate_pasting_law": {
                "latex": "\\chi_{GF} = (\\bar{G} \\chi_F) \\circ (\\chi_G F) : D_C GF \\Rightarrow \\overline{GF} D_A",
                "description": "Composite certificate pasting formula for composable morphisms A -> F -> B -> G -> C",
            },
            "loss_accumulation": {
                "latex": "\\mathsf{Loss}(GF) = G_* \\mathsf{Loss}(F) \\oplus \\mathsf{Loss}(G)",
                "description": "Componentwise accumulation and pushforward of loss ledgers across composition",
            },
            "vertical_horizontal_transport_square": {
                "latex": "\\chi_\\square : h_{\\mathsf{target}} \\circ v_{\\mathsf{source}} \\Rightarrow v_{\\mathsf{target}} \\circ h_{\\mathsf{source}}",
                "description": "2-cell compatibility for 2-axis vertical/horizontal transport square",
            },
        },
        enforcement_rules=[
            {
                "id": "MUR-RULE-001",
                "name": "No Anonymous Representation Shift",
                "statement": "Authority-bearing transport must be typed (kind declared), certified (chi_F present), and loss-ledgered where applicable.",
            },
            {
                "id": "MUR-RULE-002",
                "name": "Loss Ledger Necessity",
                "statement": "Lossy morphism kinds (quotient, forget, project, approx) without a declared Loss(F) force refusal of AuthorityPres(F).",
            },
            {
                "id": "MUR-RULE-003",
                "name": "Terminal Non-Bypass",
                "statement": "chi_F is necessary for authority transport but insufficient for target authority. Target terminalization tau_B is mandatory.",
            },
            {
                "id": "MUR-RULE-004",
                "name": "Diagonal Transport Refusal",
                "statement": "Undecomposed mixed-axis maps that perform vertical and horizontal transport simultaneously without explicit square decomposition raise DiagonalTransportRefusal.",
            },
        ],
        claim_discipline={
            "supports": "Supports certified transport of representation across regimes under explicit 2-cell certificates and loss accounting.",
            "does_not_support": "Does not support representation laundering, automatic target authority, or unledgered information erasure.",
            "narrowest_defensible_claim": "Verifies 2-cell certificate commuting squares and loss ledger composition for declared transport morphisms.",
            "next_test_needed": "Mechanized verification of loss ledger composition associativity across multi-stage compilation pipelines.",
        },
    ),
    # CODA-CS Rules Specification
    # Continuum Finite-Shadow Tower
    RuleSpec(
        paper_identity="CODA-CS",
        legacy_file_identity="004_gttc.md",
        canonical_version="v1.0",
        authority_effect="None",
        layer="Layer 3 (CS — Continuum Shadow)",
        primitives={
            "shadow_tower": "Cofinal finite shadow tower (Lambda_0, A_lambda)",
            "shadow_projection": "pi_lambda : X -> A_lambda with F_{lambda mu} o pi_lambda = pi_mu",
            "query_projection": "q_lambda(X) = q o pi_lambda",
            "query_relative_authority": "Auth_kappa(X; q)",
            "certificate_compatibility": "Compat_chi(X, Lambda_0)",
        },
        equations={
            "shadow_projection_compatibility": {
                "latex": "F_{\\lambda\\mu} \\circ \\pi_\\lambda = \\pi_\\mu \\quad (\\forall \\lambda \\le \\mu)",
                "description": "Compatibility condition for shadow projections across cofiltered transitions",
            },
            "query_relative_authority_definition": {
                "latex": "\\mathsf{Auth}_{\\kappa}(X;\\, q) := \\Sigma(\\Lambda_0:\\mathsf{CofinalSubcat}(\\Lambda)) \\left[ \\prod_{\\lambda\\in\\Lambda_0}\\mathsf{Auth}_\\lambda(q_\\lambda(X)) \\times \\mathsf{Compat}_\\chi(X,\\Lambda_0) \\right]",
                "description": "Dependent pair type defining authority for a continuum query over a cofinal shadow family",
            },
            "certificate_compatibility_definition": {
                "latex": "\\mathsf{Compat}_\\chi(X, \\Lambda_0) := \\prod_{\\lambda \\le \\mu} \\Sigma(\\chi_{\\lambda\\mu}) \\times \\prod_{\\lambda \\le \\mu \\le \\nu} \\mathsf{Paste}_\\chi(\\lambda, \\mu, \\nu, \\chi_{\\lambda\\mu}, \\chi_{\\mu\\nu}, \\chi_{\\lambda\\nu})",
                "description": "Pairwise certificates and triple pasting coherence across shadow tower",
            },
            "renormalized_shadow_transport_law": {
                "latex": "\\tau_\\mu V_\\mu D_\\mu(q_\\mu(R_{\\lambda\\mu}A_\\lambda)) = \\rho_{\\lambda\\mu} \\left( \\tau_\\lambda V_\\lambda D_\\lambda(q_\\lambda(A_\\lambda)) \\right)",
                "description": "GTTC-R1 terminal-refinement equivariance condition across scale transitions",
            },
            "continuum_residual_interface": {
                "latex": "\\operatorname{Resid}_\\Lambda([\\delta]) := \\tau_{\\mathrm{res}}(\\operatorname{cofib}(c_{\\Lambda, [\\delta]}))",
                "description": "Handoff mapping non-absorbed shadow coherence defects into CODA-A cofiber terminals",
            },
        },
        enforcement_rules=[
            {
                "id": "CS-RULE-001",
                "name": "Finite-Shadow Discipline",
                "statement": "Continuum limits or tower coherence alone do not construct authority: X in Omega_kappa does not imply Auth_kappa(X; q).",
            },
            {
                "id": "CS-RULE-002",
                "name": "Query-Relative Authority Scoping",
                "statement": "Authority is strictly query-relative. Authorizing query q does not grant object-level authority over X.",
            },
            {
                "id": "CS-RULE-003",
                "name": "Cofinal Authorized Support Requirement",
                "statement": "Every admitted continuum query must factor through a cofinal family of authorized finite shadows.",
            },
            {
                "id": "CS-RULE-004",
                "name": "Typed Refusal Protocol",
                "statement": "Tower failure must return typed refusal (NoFiniteShadow, NoCofinalAuthorizedShadow, ShadowCoherenceFailure, UnreflectedContinuumClaim, TransportViolation, BudgetUnknown, NoTerminal).",
            },
        ],
        claim_discipline={
            "supports": "Supports query-relative authorization of continuum models through cofinal finite shadow profiles.",
            "does_not_support": "Does not support unreflected continuum claims, infinite-horizon authority without finite shadows, or global green status.",
            "narrowest_defensible_claim": "Verifies profile factorization and cofinal shadow certificate pasting for specific declared queries.",
            "next_test_needed": "Automated verification of cofinal shadow profile factorization for multi-scale grid queries.",
        },
    ),
    # CODA-CS to Q Bridge Rules Specification
    # Bridge Factorization & Generator Semigroups
    RuleSpec(
        paper_identity="CODA-CS-Q-BRIDGE",
        legacy_file_identity="005_coda_cs_q_bridge.md",
        canonical_version="v0.9",
        authority_effect="None",
        layer="Layer 4 (CS-Q — Continuum Shadow to Continuum Bridge)",
        primitives={
            "bridge_packet_14": "B_q = (Lambda, A_lambda, F_{lambda mu}, chi_{lambda mu}, L, eta, X, pi_lambda, q, Prof, q_bar, D, V, tau)",
            "admission_8_step": [
                "FinitePacketValidity",
                "TowerCoherence",
                "CompletionWitness",
                "QHeldDebts",
                "profile_factorization",
                "RouteIndependence",
                "ReflectionDescent",
                "TerminalAgreement",
            ],
            "profile_map": "Prof_{Lambda_0}: X -> { (a_lambda) | F_{lambda mu}(a_lambda) = a_mu }",
        },
        equations={
            "forward_factorization_theorem": {
                "latex": "q = \\bar{q} \\circ \\operatorname{Prof} \\implies \\bigl( \\operatorname{Prof}(x) = \\operatorname{Prof}(y) \\implies q(x) = q(y) \\bigr)",
                "description": "Forward direction: query factorization implies profile fiber constancy",
            },
            "image_reverse_iff_theorem": {
                "latex": "\\text{fiber constancy} \\iff \\text{well-defined factor on ImagePoint carrier}",
                "description": "Constructive reverse on bundled image carrier (ImagePoint: value + witness + equality)",
            },
            "admission_packet_schema": {
                "latex": "\\mathcal{B}_q := \\bigl(\\Lambda, A_\\lambda, F_{\\lambda\\mu}, \\chi_{\\lambda\\mu}, \\mathcal{L}, \\eta, X, \\pi_\\lambda, q, \\operatorname{Prof}, \\bar{q}, D, V, \\tau\\bigr)",
                "description": "14-slot bridge packet schema anchoring finite shadow parameters and verifier components",
            },
            "named_terminalizer_agreement": {
                "latex": "\\tau_Q(q(x)) = \\tau_{\\mathrm{CODA\\text{-}CS}}(\\bar{q}(\\operatorname{Prof}(x)))",
                "description": "Pointwise agreement of named terminalizer functions for factored queries",
            },
        },
        enforcement_rules=[
            {
                "id": "CS-Q-RULE-001",
                "name": "Image Reverse Scope Fence",
                "statement": "Image reverse is valid only on ImagePoint carrier. Total reverse on all of beta without a section or choice is OPEN.",
            },
            {
                "id": "CS-Q-RULE-002",
                "name": "8-Step Admission Obligation",
                "statement": "Paper B_q 8-step admission is a typed obligation schema; continuum semantic soundness of all 8 steps is OPEN.",
            },
            {
                "id": "CS-Q-RULE-003",
                "name": "Named Terminalizer Boundary",
                "statement": "Named terminalizer agreement is mechanized for explicit map pairs only; general authority terminalizers remain OPEN.",
            },
            {
                "id": "CS-Q-RULE-004",
                "name": "Non-Authority Effect",
                "statement": "The CS-Q bridge types admission obligations; it does not mint continuum authority (AuthorityEffect: None).",
            },
        ],
        claim_discipline={
            "supports": "Supports forward factorization proof and constructive image-restricted reverse on ImagePoint carriers.",
            "does_not_support": "Does not support total-beta reverse without choice, continuum-self-proving admission steps, or GlobalGreen promotion.",
            "narrowest_defensible_claim": "Proves profile fiber constancy from factorization and constructs image-restricted factor maps.",
            "next_test_needed": "Automated checking of 14-slot BridgePacket14 schema completeness against Python BridgePacketCore.",
        },
    ),
    # CODA-Q Rules Specification
    # Level Q Quarantined Frontier Probes
    RuleSpec(
        paper_identity="CODA-Q",
        legacy_file_identity="008_coda_q.md",
        canonical_version="v1.0.2",
        authority_effect="None",
        layer="Layer 5 (Q — The Continuum)",
        primitives={
            "q_box": "Q = (question, scope, forbidden_promotions)",
            "q_probe": "p_Q = (Q, claim, budget, representation)",
            "q_packet": "P_Q = (definitions, observer, representation, allowed_moves, verifier, terminalizer, budget)",
            "q_obstruction": "Omega_Q(P_Q) = locate(AttemptedDescent(P_Q) not in T_auth)",
            "q_residual": "R_Q = Residual(Q, P_Q, Omega_Q)",
            "q_status": [
                "toy_descent",
                "partial_descent",
                "representation_only",
                "obstruction_found",
                "no_known_lift",
                "survivor",
                "refuted",
                "do_not_publish_as_claim",
            ],
        },
        equations={
            "q_receipt_pipeline": {
                "latex": "Q \\longrightarrow P_Q \\longrightarrow D(P_Q) \\longrightarrow \\Omega_Q \\longrightarrow R_Q \\longrightarrow P_{\\mathrm{next}}",
                "description": "Quarantine probe pipeline mapping large question into obstruction receipt and next probe",
            },
            "q_firewall": {
                "latex": "\\mathsf{QStatus}(P_Q) \\not\\implies \\mathsf{Authority}(Q)",
                "description": "Q receipt status does not confer authority over the frontier question",
            },
            "primitive_descent": {
                "latex": "\\mathsf{PrimitiveDescent}_M(x) := \\mathsf{noticed}_M(x) \\wedge \\mathsf{measured}_M(x) \\wedge \\mathsf{repeated}_M(x) \\wedge \\mathsf{compared}_M(x) \\wedge \\mathsf{shared}_M(x)",
                "description": "Multi-aspect primitive descent replacing unindexed being",
            },
            "mode_being": {
                "latex": "\\mathsf{ModeBeing}_M(x) := \\mathsf{PrimitiveDescent}_M(x) \\wedge \\mathsf{terminalized}_M(x)",
                "description": "Mode-indexed being defined as primitive descent plus terminalization",
            },
            "finite_descent_permission": {
                "latex": "\\mathsf{FiniteDescentPermission}_{\\mathsf{shadow}}(\\mathsf{target}) := \\exists F:\\mathsf{Profile}\\to\\mathsf{Target},\\; \\forall x,\\ F(\\operatorname{prof}(x))=\\mathsf{target}(x)",
                "description": "Permission to assert a target claim requires explicit decoder factorization through declared profile",
            },
            "disjoint_coproduct_q_or_authority": {
                "latex": "\\mathsf{QOrAuthority} := \\mathsf{q}(\\mathsf{QStatus}) \\sqcup \\mathsf{authority}(\\mathsf{AuthorityTerminal})",
                "description": "Pointwise constructor disjointness of Q receipt statuses and authority terminals",
            },
        },
        enforcement_rules=[
            {
                "id": "CODA-Q-RULE-001",
                "name": "Quarantine Discipline",
                "statement": "Level Q publishes frontier probes and obstruction receipts; it does not mint authority or solve frontier questions.",
            },
            {
                "id": "CODA-Q-RULE-002",
                "name": "Profile Collision Blocks Factorization",
                "statement": "If two worlds share a profile prof(a) = prof(b) but have target(a) != target(b), decoder factorization is impossible.",
            },
            {
                "id": "CODA-Q-RULE-003",
                "name": "Descent Is Primitive",
                "statement": "Being is not primitive; primitive descent under a declared engagement mode is primitive.",
            },
            {
                "id": "CODA-Q-RULE-004",
                "name": "Q Admission Debt Completeness",
                "statement": "QHeld requires complete debt: finite shadow, refinement relation, declared topology, convergence route, descent trigger.",
            },
        ],
        claim_discipline={
            "supports": "Supports frontier question quarantine, obstruction receipt emission, and profile collision identification.",
            "does_not_support": "Does not support quantum ontology, consciousness claims, RH proofs, or uncertified authority promotion.",
            "narrowest_defensible_claim": "Localizes specific obstruction classes preventing finite descent of frontier probes.",
            "next_test_needed": "Automated verification of QAdmissionDebt gap detection on incomplete Q probe submissions.",
        },
    ),
    # CODA-A Rules Specification
    # Typed Residual Closure
    RuleSpec(
        paper_identity="CODA-A",
        legacy_file_identity="005_gtta.md",
        canonical_version="v1.0",
        authority_effect="None",
        layer="Layer 6 (A — Anomalon Register)",
        primitives={
            "ambient_category": "Category C with finite limits and pushouts",
            "closure_discipline": "Lambda = (Close_Lambda, c_Lambda, Cofib, tau_res, T_res)",
            "closure_unit": "c_{Lambda, X} : X -> Close_Lambda(X)",
            "residual_object": "R_Lambda(X) = Cofib(c_{Lambda, X}) ~= Close_Lambda(X) union_X *",
            "anomalon_terminal": "Omega_{LambdaOmega}(X) = tau_res(R_Lambda(X))",
            "canonical_residual": "A-frak(X) = cofib(epsilon_X) via shadow reflection U_3",
        },
        equations={
            "residual_handoff_pipeline": {
                "latex": "X \\xrightarrow{c_\\Lambda} \\operatorname{Close}_\\Lambda(X) \\xrightarrow{\\operatorname{cofib}} R_\\Lambda(X) \\xrightarrow{\\tau_{\\mathrm{res}}} \\Omega_{\\Lambda\\Omega}(X)",
                "description": "Pipeline mapping failed closure attempt into typed residual cofiber terminal",
            },
            "homological_classification": {
                "resolved_exact": "[r] = 0 \\implies \\mathsf{ResolvedExact}",
                "closed_residual": "[r] \\neq 0 \\land \\bar{d}_1[r] = 0 \\implies \\mathsf{ClosedResidual} / \\mathsf{Anomalon}",
                "open_residual": "\\bar{d}_1[r] \\neq 0 \\implies \\mathsf{OpenResidual}",
            },
            "first_unresolved_index": {
                "latex": "n_0 := \\min \\{ n \\in \\mathbb{N} : R^{(n)}_\\Lambda \\not\\simeq 0 \\}",
                "description": "First unresolved coherence level acting as dependency cut for higher-dimensional checks",
            },
            "lift_transition_ledger": {
                "latex": "\\mathsf{Trans}_F(R) = \\mathsf{Split?} + \\bigoplus_i \\mathsf{AtomTrans}(R_i)",
                "description": "Transition outcomes under lift F: Kill, Close, Raise, PersistOpen, Refused, Split",
            },
            "residual_non_creation_theorem": {
                "latex": "\\operatorname{Nat}(\\Omega_{\\Lambda\\Omega}, \\mathsf{Auth}) = \\varnothing",
                "description": "Theorem proving no natural transformation exists from residual terminal to authority",
            },
        },
        enforcement_rules=[
            {
                "id": "CODA-A-RULE-001",
                "name": "Doctrine of Residual Honesty",
                "statement": "Failed closure must be terminalized as typed residual (ClosureAbsorbed, ClosedResidual, OpenResidual, LiftRequired, RefusedClosure), never hidden or passed as authority.",
            },
            {
                "id": "CODA-A-RULE-002",
                "name": "Evidence Is Not Authority",
                "statement": "CertifiedResidual(r) does not equal Auth(claim). Exposing residue organizes boundaries but mints no authority.",
            },
            {
                "id": "CODA-A-RULE-003",
                "name": "No Silent Mutation on Lift",
                "statement": "If lift F mutates protected skeleton U F(q) != q, it must return a LossLedger. Silent mutation invalidates authority preservation.",
            },
            {
                "id": "CODA-A-RULE-004",
                "name": "n_0 Dependency Cut",
                "statement": "Higher-dimensional coherence checks (n > n_0) are conditional until the first unresolved residual n_0 is resolved or terminalized.",
            },
        ],
        claim_discipline={
            "supports": "Supports homological typing of unabsorbed residuals, cofiber formation, and lift transition ledgers.",
            "does_not_support": "Does not support treating residuals as authority, origin of difference claims, or uncertified closure pass.",
            "narrowest_defensible_claim": "Classifies residual cofiber outcomes into exact, closed, open, lift-required, or refused terminals.",
            "next_test_needed": "Mechanized verification of atomic lift transition outcomes (Kill/Close/Raise/Split) on synthetic cofiber complexes.",
        },
    ),
    # CODA-OR Rules Specification
    # Comparison Envelope
    RuleSpec(
        paper_identity="CODA-OR",
        legacy_file_identity="003_gtor.md",
        canonical_version="v1.0",
        authority_effect="None",
        layer="Layer 7 (OR — Omniversal Re-Presentation)",
        primitives={
            "comparison_envelope": "Omega_O-frak := Comp_W(Reg_chi)",
            "embedding": "i_2^chi : Omega_chi -> Omega_O-frak",
            "authority_support_sieve": "Supp_Auth(X) = { u: A -> X | A in Reg_chi, A has inhabited authority, chi_u defined }",
            "diagram_defect": "delta_square = D_D H F - D_D K G",
            "enriched_environment": "E = (M, ||.||, d_0, d_1)",
        },
        equations={
            "completion_envelope_definition": {
                "latex": "\\Omega_{\\mathfrak{O}} := \\operatorname{Comp}_W(\\mathbf{Reg}_{\\chi})",
                "description": "Restricted finite weighted bi-completion of certified representation regimes",
            },
            "support_sieve_definition": {
                "latex": "\\operatorname{Supp}_{\\mathsf{Auth}}(X) = \\{ u: A \\to X \\mid A \\in \\mathbf{Reg}_\\chi, \\mathsf{Auth}(A) \\neq \\varnothing, \\chi_u \\downarrow \\}",
                "description": "Certified authority-support sieve collecting authority-bearing source regimes",
            },
            "diagram_quotient_norm": {
                "latex": "\\Phi_\\square([\\delta]) = \\inf_{\\alpha \\in C^0_\\square} \\|\\delta - d_0 \\alpha\\|_{1, \\omega}",
                "description": "Quotient norm measuring unrepairable comparison square defect",
            },
            "monodromy_defect": {
                "latex": "\\delta_{\\mathrm{loop}} = \\chi_{\\mathcal{L}} - \\operatorname{id}_{D_{A_0}}",
                "description": "Monodromy defect around a loop of regime transports",
            },
            "residual_handoff": {
                "latex": "\\operatorname{Resid}_\\square(\\delta) := \\tau_{\\mathrm{res}}(\\operatorname{cofib}(c_{\\square, \\delta}))",
                "description": "Residual handoff protocol forwarding diagram defects to CODA-CS/CODA-A without authority",
            },
        },
        enforcement_rules=[
            {
                "id": "OR-RULE-001",
                "name": "Anti-Laundering Doctrine",
                "statement": "Membership in the comparison envelope does not create authority: X in Omega_O-frak does not imply Auth(X).",
            },
            {
                "id": "OR-RULE-002",
                "name": "Support Sieve Necessity",
                "statement": "An empty authority support sieve Supp_Auth(X) = empty forces hard authority refusal.",
            },
            {
                "id": "OR-RULE-003",
                "name": "Weak 2-Terminal Non-Assumption",
                "statement": "Existence of a universal/omniversal comparison object Omega is not assumed; it must be constructed and certified.",
            },
            {
                "id": "OR-RULE-004",
                "name": "Defect Exposure over Consensus",
                "statement": "Disagreements between regimes must be recorded as typed diagram defects Q_square^1 rather than silently averaged.",
            },
        ],
        claim_discipline={
            "supports": "Supports organizing, comparing, and computing weighted limits of certified representation regimes.",
            "does_not_support": "Does not support manufacturing aggregate authority from consensus, limits, or colimits.",
            "narrowest_defensible_claim": "Measures and classifies diagram defects delta_square across multi-observer evaluation squares.",
            "next_test_needed": "Automated verification of diagram defect classification across 4-case trichotomy on synthetic evaluator matrices.",
        },
    ),
    # CODA-FDA Rules Specification
    # Finite Descent Standing Authorization Gate
    RuleSpec(
        paper_identity="CODA-FDA",
        legacy_file_identity="001_coda_fda.md",
        canonical_version="v1.0",
        authority_effect="None",
        layer="Layer 8 (FDA — Finite Descent Authority)",
        primitives={
            "descent_packet": "P_s = (K_s, E_s, V_s, tau_s, Lambda_s)",
            "pipeline": "P -> rho -> G -> eta -> R -> D -> C_fin -> V -> Fib -> tau -> Term",
            "authority_type": "AuthStanding_S(p) := Sigma(t:T_S) (Pi_S#(p) = inl(t) and IsAuth_S(t))",
            "verifier_fiber": "R_p = { r in E_s : V_s(r, z_p) = 1 }",
            "output_fiber": "O_p = { o(r, z_p) : r in R_p }",
        },
        equations={
            "authority_standing_dependent_pair": {
                "latex": "\\mathsf{AuthStanding}_S(p) := \\Sigma(t:\\mathbb{T}_S) \\left( \\Pi_S^\\sharp(p) = \\mathsf{inl}(t) \\wedge \\mathsf{IsAuth}_S(t) \\right)",
                "description": "Dependent pair type for finite standing authority under system S",
            },
            "refusal_law": {
                "latex": "\\neg D(p) \\implies \\neg \\mathsf{Auth}(p)",
                "description": "Absence of accepted finite descent forces refusal of authority",
            },
            "terminal_taxonomy": {
                "no_rule": "R_p = \\varnothing (exhaustive search)",
                "budget_unknown": "R_p = \\varnothing (non-exhaustive / budget limit)",
                "unique_rule": "|R_p| = 1",
                "unique_output": "|R_p| > 1, |O_p| = 1",
                "non_unique": "|R_p| > 1, |O_p| > 1",
            },
        },
        enforcement_rules=[
            {
                "id": "FDA-RULE-001",
                "name": "Refusal Law Enforcement",
                "statement": "Any claim lacking an accepted finite descent packet D(p) = inl(c) must be refused authority.",
            },
            {
                "id": "FDA-RULE-002",
                "name": "Seven-Guard Verification",
                "statement": "IsAuth_S(t) requires verifying all 7 guards (packet completeness, verifier replay, terminal alignment, budget, lift, scope, trust root).",
            },
            {
                "id": "FDA-RULE-003",
                "name": "Exhaustive Search Classification",
                "statement": "Empty candidate fiber R_p must be classified as NoRule if search was exhaustive, or BudgetUnknown if search was truncated.",
            },
            {
                "id": "FDA-RULE-004",
                "name": "Terminal Non-Bypass",
                "statement": "Observation-side evidence or transport certificates alone cannot bypass explicit terminalization tau_s.",
            },
        ],
        claim_discipline={
            "supports": "Supports 5-field packet verification, candidate fiber classification, and authority refusal for unverified proposals.",
            "does_not_support": "Does not support uncertified authority creation, global green claims, or infinite-horizon authorization without finite shadows.",
            "narrowest_defensible_claim": "Calculates candidate fiber cardinality and enforces 7-guard validation over finite descent packets.",
            "next_test_needed": "Automated replay test of 7-guard validation suite against synthetic non-unique and budget-exhausted descent packets.",
        },
    ),
    # CODA-GTLA Rules Specification
    # General Theory of Layered Authority & Master Normal Form
    RuleSpec(
        paper_identity="CODA-GTLA",
        legacy_file_identity="009_coda_gtla.md",
        canonical_version="v1.0",
        authority_effect="None",
        layer="Layer 9 (GTLA — General Theory of Layered Authority)",
        primitives={
            "pipeline": "Pi^# = tau^# o_K V^# o_K D^# o_K eta^# o_K rho^#",
            "terminal_partition": "T = T_auth u+ T_res u+ F_term",
            "firewall": "GTLA-T9 Non-Promotion Firewall",
            "normal_form": "MasterNormalFormOutcome = (diagnostic, routing, authority)",
        },
        equations={
            "terminal_coproduct_disjointness": {
                "latex": "\\mathbb{T} = \\mathbb{T}_{\\mathrm{auth}} \\sqcup \\mathbb{T}_{\\mathrm{res}} \\sqcup \\mathbb{F}_{\\mathrm{term}}",
                "description": "Strictly disjoint three-way terminal partition",
            },
            "non_promotion_firewall": {
                "latex": "(\\Phi_1 = 0 \\wedge \\neg \\mathsf{Licensed}) \\implies \\mathbb{F}_{\\mathrm{term}}",
                "description": "GTLA-T9: an unlicensed zero defect routes to F_term (Refused)",
            },
            "kleisli_composition": {
                "latex": "\\Pi_S^\\sharp = \\tau_S^\\sharp \\circ_K \\mathcal{V}_S^\\sharp \\circ_K \\mathcal{D}_S^\\sharp \\circ_K \\eta_S^\\sharp \\circ_K \\rho_S^\\sharp",
                "description": "Master Normal Form Kleisli composition over the refusal monad",
            },
        },
        enforcement_rules=[
            {
                "id": "GTLA-RULE-001",
                "name": "Terminal Partition Disjointness",
                "statement": "Every pipeline terminal must inhabit exactly one of T_auth, T_res, or F_term; cross-partition inhabitation is prohibited.",
            },
            {
                "id": "GTLA-RULE-002",
                "name": "Non-Promotion Firewall Enforcement",
                "statement": "Zero defect evidence (Phi_1 = 0) without a verified external license must route to F_term (Refused); it must never route to T_auth or T_res.",
            },
            {
                "id": "GTLA-RULE-003",
                "name": "Three-Axis Factorization",
                "statement": "Outputs must factor into three explicit orthogonal axes: diagnostic class, routing terminal, and authority outcome.",
            },
            {
                "id": "GTLA-RULE-004",
                "name": "Refusal Monad Propagation",
                "statement": "Any refusal encountered during pipeline stage evaluation short-circuits to F_term without minting authority.",
            },
        ],
        claim_discipline={
            "supports": "Supports Master Normal Form pipeline evaluation, three-axis outcome factoring, and GTLA-T9 firewall enforcement.",
            "does_not_support": "Does not support unearned authority upgrade, semantic correctness from zero defect alone, or bypass of external cryptographic license.",
            "narrowest_defensible_claim": "Terminalizes 9-layer pipeline execution into pairwise disjoint partitions and enforces non-promotion firewalling.",
            "next_test_needed": "Automated verification of GTLA pipeline stage transitions against adversarial unsealed evaluation inputs.",
        },
    ),
)

CONTRACTS: dict[str, _Record] = {
    contract.contract_id: contract
    for group in (
        RUST_STATE_CONTRACTS,
        RUST_FILE_CONTRACTS,
        EXECUTION_CONTRACTS,
        PACKET_CONTRACTS,
    )
    for contract in group
}
