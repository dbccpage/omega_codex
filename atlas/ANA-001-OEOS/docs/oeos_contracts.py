"""OEOS host and operating-system contracts, plus the Pydantic models for all OEOS contracts.

The engine contracts are in engine_contracts.py and the economics, biology and
machine-learning contracts are in science_contracts.py. AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Iterable
from typing import Any

from pydantic import BaseModel, ConfigDict, model_validator


class Contract(BaseModel):
    model_config = ConfigDict(extra="allow", populate_by_name=True)

    schema_version: str = "omega.contract.v1"
    contract_id: str
    title: str | None = None
    kind: str | None = None
    status: str | None = None
    layer: str | int | None = None
    crate: str | None = None
    module: str | None = None
    file: str | None = None
    rust_binding: dict[str, Any] | None = None
    symbols: list[str] | None = None
    owns: list[str] | None = None
    relationships: dict[str, Any] | None = None


class RustFileContract(Contract):
    """A contract for one Rust source file. rust_binding follows crate, module and file."""

    kind: str = "rust_file_contract"
    status: str = "active"
    crate: str
    module: str
    file: str
    authority_effect: str = "none"
    evidence_ceiling: str = "LocalReplay"
    relationships: dict[str, Any] = {"extends": ["urn:omega:governance:base_contract:v1.0.0"]}
    does_not_own: list[str] = ["authority_promotion", "unscoped_claims"]

    @model_validator(mode="after")
    def _bind_rust_file(self) -> RustFileContract:
        self.rust_binding = {"crate": self.crate, "module": self.module, "file": self.file}
        return self


def index_contracts(contracts: Iterable[Contract]) -> dict[str, Contract]:
    """Index contracts by contract_id, refusing a repeated id."""
    by_id: dict[str, Contract] = {}
    for contract in contracts:
        if contract.contract_id in by_id:
            raise ValueError(f"duplicate contract_id: {contract.contract_id}")
        by_id[contract.contract_id] = contract
    return by_id


CONTRACTS = index_contracts(
    [
        RustFileContract(
            contract_id="urn:omega:rust:constants:lib:v1.0.0",
            title="Lib Module",
            crate="constants",
            file="crates_rs/constants/src/lib.rs",
            module="lib",
            symbols=[],
            owns=["lib"],
        ),
        RustFileContract(
            contract_id="urn:omega:rust:constants:numeric_constants:v1.0.0",
            title="Numeric Constants Module",
            crate="constants",
            file="crates_rs/constants/src/numeric_constants.rs",
            module="numeric_constants",
            symbols=[],
            owns=["numeric_constants"],
        ),
        Contract(
            contract_id="urn:omega:constitution:base_host_contract:v1.0.0",
            title="Abstract Host Contract",
            kind="host_contract",
            status="active",
            layer="09_host",
            role="HostPort",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {"contracts": [], "proof_obligations": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {"may_emit": []},
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": True,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_contract:v1.0.0",
                ],
            },
            doctrine={
                "summary": "Shared abstract constraints for all host_contract documents.",
                "non_role": [
                    "authority_minting",
                    "policy_decision",
                    "self_certification",
                    "state_transition",
                    "mathematical_fact_or_witness_creation",
                    "evidence_promotion",
                    "evaluator_decision",
                    "action_license_issuance",
                    "terminal_verdict",
                ],
                "canonical_invariant": "This contract is structural and AuthorityEffect None. Inheritance supplies shared shape and negative-capability rules without increasing authority.",
            },
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:crate:controller:v2.0.0",
            title="Presentation Use Case Controller",
            kind="host_contract",
            layer="10_math_crates",
            role="Kernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Controller mapping presentation inputs to use case command execution.",
                "invariants": [
                    "Controllers validate request schemas at boundary.",
                    "Controllers map Result responses to presentation view models.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "ControllerCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:crate:dbcontext:v2.0.0",
            title="Persistence Unit of Work Context",
            kind="host_contract",
            layer="10_math_crates",
            role="Kernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Unit of Work context managing atomic database transactions and event outbox.",
                "invariants": [
                    "Mutations commit atomically with outbox events.",
                    "Rollback restores clean pre-transaction state.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "DbcontextCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            contract_id="urn:omega:oeos:artifact_ref:v1.0.0",
            title="Artifact Reference Handle",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="ArtifactReference",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": ["urn:omega:oeos:cas_store:v1.0.0"],
                    "proof_obligations": [
                        {
                            "id": "ART-INV-001",
                            "statement": "A reference binds the raw SHA-256 of exact bytes, byte length, media type, and optional schema URN.",
                            "verification_status": "open",
                        },
                        {
                            "id": "ART-INV-002",
                            "statement": "A reference carries no live payload and cannot override the digest of the referenced bytes.",
                            "verification_status": "open",
                        },
                        {
                            "id": "ART-INV-003",
                            "statement": "Dereferencing requires the declared CAS port and a separately valid host capability.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "ARTIFACT_DIGEST_MISMATCH",
                        "ARTIFACT_REF_MALFORMED",
                        "ARTIFACT_SIZE_MISMATCH",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "artifact_identity_fields",
                        "type": "urn:omega:oeos:type:artifact_identity_fields:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "artifact_ref",
                        "type": "urn:omega:oeos:type:artifact_ref:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "ARTIFACT_DIGEST_MISMATCH",
                    "ARTIFACT_REF_MALFORMED",
                    "ARTIFACT_SIZE_MISMATCH",
                ],
                "platform_requirements": [
                    {
                        "profile": "portable_reference",
                        "requirements": ["strict_utf8_metadata", "sha256_exact_byte_domain"],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares the immutable host reference shape used to locate exact bytes in a declared CAS root.",
                "non_role": [
                    "payload_interpretation",
                    "provenance_certification",
                    "capability_minting",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "does_not_promote_referenced_bytes_to_evidence",
                ],
                "invariants": [
                    "raw_digest_and_semantic_identity_are_distinct_domains",
                    "dereference_rechecks_length_and_raw_digest",
                ],
                "allowed_operations": [
                    "construct_validated_reference",
                    "resolve_reference_through_cas_port",
                ],
                "forbidden_operations": ["attach_mutable_payload", "reinterpret_digest_domain"],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:capability_guard:v1.0.0",
            title="Host Capability Guard",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="CapabilityGuard",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [],
                    "proof_obligations": [
                        {
                            "id": "CAP-INV-001",
                            "statement": "Host capabilities are integrity-bound under an explicitly declared key-custody profile.",
                            "verification_status": "open",
                        },
                        {
                            "id": "CAP-INV-002",
                            "statement": "Delegation can only attenuate permissions, resource scope, quota, and lifetime.",
                            "verification_status": "open",
                        },
                        {
                            "id": "CAP-INV-003",
                            "statement": "A host capability has no parser, coercion, or constructor path into a kernel ActionLicense.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "CAPABILITY_EXPIRED",
                        "CAPABILITY_INTEGRITY_REFUSED",
                        "CAPABILITY_SCOPE_REFUSED",
                        "CAPABILITY_WIDENING_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "capability_request",
                        "type": "urn:omega:oeos:type:host_capability_request:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "host_capability",
                        "type": "urn:omega:oeos:type:host_capability:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "CAPABILITY_EXPIRED",
                    "CAPABILITY_INTEGRITY_REFUSED",
                    "CAPABILITY_SCOPE_REFUSED",
                    "CAPABILITY_WIDENING_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "process_local_hmac_reference",
                        "requirements": [
                            "declared_key_custody_lifetime",
                            "constant_time_integrity_comparison",
                            "nonce_replay_tracking",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares attenuation-only host permissions for enumerated machine effects under a named integrity profile.",
                "non_role": [
                    "action_license_issuance",
                    "evaluator_decision",
                    "semantic_authorization",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "integrity_binding_is_not_claimed_unforgeable",
                ],
                "invariants": [
                    "child_permissions_are_a_subset_of_parent_permissions",
                    "capability_and_action_license_are_disjoint_types",
                ],
                "allowed_operations": [
                    "issue_process_local_root_capability",
                    "attenuate_host_capability",
                    "verify_host_capability_integrity",
                ],
                "forbidden_operations": ["widen_permissions", "convert_to_action_license"],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:carrier_memory:v1.0.0",
            title="Host Buffer and Memory Boundary",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="CarrierMemory",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": ["urn:omega:oeos:resource_quota:v1.0.0"],
                    "proof_obligations": [
                        {
                            "id": "MEM-INV-001",
                            "statement": "Host buffers are bounded by the request quota and never define the mathematical carrier they encode.",
                            "verification_status": "open",
                        },
                        {
                            "id": "MEM-INV-002",
                            "statement": "Canonical input bytes are exposed read-only or copied before candidate mutation.",
                            "verification_status": "open",
                        },
                        {
                            "id": "MEM-INV-003",
                            "statement": "Buffer release and accounting are explicit and independently testable for the declared implementation profile.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "BUFFER_BOUNDS_REFUSED",
                        "BUFFER_QUOTA_REFUSED",
                        "READ_ONLY_BUFFER_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "exact_payload_bytes",
                        "type": "urn:omega:oeos:type:exact_bytes:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "bounded_buffer_handle",
                        "type": "urn:omega:oeos:type:bounded_buffer_handle:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "BUFFER_BOUNDS_REFUSED",
                    "BUFFER_QUOTA_REFUSED",
                    "READ_ONLY_BUFFER_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "portable_process_memory",
                        "requirements": ["allocation_accounting", "explicit_buffer_lifetime"],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares bounded host-memory handling for exact bytes while leaving all carrier semantics inward.",
                "non_role": [
                    "mathematical_carrier_definition",
                    "schema_admission",
                    "candidate_evaluation",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "process_memory_does_not_define_carrier_identity",
                ],
                "invariants": [
                    "canonical_input_buffers_are_not_mutated_in_place",
                    "allocation_is_charged_to_one_declared_quota",
                ],
                "allowed_operations": [
                    "allocate_bounded_buffer",
                    "expose_read_only_bytes",
                    "copy_for_host_task",
                ],
                "forbidden_operations": [
                    "mutate_canonical_input_in_place",
                    "infer_mathematical_type_from_memory_layout",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:cas_store:v1.0.0",
            title="Immutable Content-Addressed Store",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="ContentAddressableStorage",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [
                        "urn:omega:oeos:capability_guard:v1.0.0",
                        "urn:omega:oeos:filesystem_adapter:v1.0.0",
                    ],
                    "proof_obligations": [
                        {
                            "id": "CAS-INV-001",
                            "statement": "Stored objects are addressed only by SHA-256 of their exact stored bytes within one declared CAS root.",
                            "verification_status": "open",
                        },
                        {
                            "id": "CAS-INV-002",
                            "statement": "The immutable CAS interface exposes put, get, has, and verify operations but no deletion operation.",
                            "verification_status": "open",
                        },
                        {
                            "id": "CAS-INV-003",
                            "statement": "Reads independently recompute byte length and raw digest before returning an object.",
                            "verification_status": "open",
                        },
                        {
                            "id": "CAS-INV-004",
                            "statement": "Refusal leaves the admitted CAS tree census byte-for-byte unchanged for the verified transaction profile.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "CAS_COLLISION_REFUSED",
                        "CAS_CORRUPTION_REFUSED",
                        "CAS_OBJECT_LIMIT_REFUSED",
                        "CAS_REDIRECT_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "exact_object_bytes",
                        "type": "urn:omega:oeos:type:exact_bytes:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "raw_sha256_artifact_ref",
                        "type": "urn:omega:oeos:type:artifact_ref:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "CAS_COLLISION_REFUSED",
                    "CAS_CORRUPTION_REFUSED",
                    "CAS_OBJECT_LIMIT_REFUSED",
                    "CAS_REDIRECT_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "windows_filesystem_cas",
                        "requirements": [
                            "exclusive_creation",
                            "static_reparse_point_refusal",
                            "verified_short_read_write_loops",
                        ],
                        "verification_status": "requirements_only",
                    },
                    {
                        "profile": "posix_filesystem_cas",
                        "requirements": [
                            "exclusive_creation",
                            "static_symlink_refusal",
                            "verified_short_read_write_loops",
                        ],
                        "verification_status": "requirements_only",
                    },
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares a write-once exact-byte store scoped to one configured CAS root.",
                "non_role": [
                    "payload_execution",
                    "artifact_semantic_interpretation",
                    "evidence_promotion",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "deduplication_is_not_claimed_beyond_one_declared_cas_root",
                    "static_redirect_checks_do_not_establish_general_toctou_safety",
                ],
                "invariants": [
                    "object_key_is_sha256_of_exact_stored_bytes",
                    "immutable_interface_has_no_delete_operation",
                ],
                "allowed_operations": [
                    "put_exact_bytes_exclusively",
                    "get_and_verify_exact_bytes",
                    "test_object_presence",
                ],
                "forbidden_operations": [
                    "delete_object",
                    "mutate_object_in_place",
                    "execute_stored_payload",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:composition_root:v1.0.0",
            title="Immutable OEOS Composition Root",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="CompositionRoot",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [
                        "urn:omega:oeos:capability_guard:v1.0.0",
                        "urn:omega:oeos:cas_store:v1.0.0",
                        "urn:omega:oeos:filesystem_adapter:v1.0.0",
                        "urn:omega:oeos:process_manager:v1.0.0",
                        "urn:omega:oeos:worker_host:v1.0.0",
                    ],
                    "proof_obligations": [
                        {
                            "id": "CMP-INV-001",
                            "statement": "Required bindings are exact, unique, complete, and acyclic before the root freezes.",
                            "verification_status": "open",
                        },
                        {
                            "id": "CMP-INV-002",
                            "statement": "Missing, duplicate, partial, dynamically injected, or cyclic bindings fail startup closed.",
                            "verification_status": "open",
                        },
                        {
                            "id": "CMP-INV-003",
                            "statement": "Freezing host bindings neither activates proposed contracts nor grants inward authority.",
                            "verification_status": "open",
                        },
                        {
                            "id": "CMP-INV-004",
                            "statement": "Configuration and task implementation identities are bound before any host request executes.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "COMPOSITION_CYCLE_REFUSED",
                        "COMPOSITION_DUPLICATE_REFUSED",
                        "COMPOSITION_MISSING_REFUSED",
                        "COMPOSITION_UNFROZEN_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "exact_host_bindings",
                        "type": "urn:omega:oeos:type:exact_host_bindings:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "frozen_composition_root",
                        "type": "urn:omega:oeos:type:frozen_composition_root:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "COMPOSITION_CYCLE_REFUSED",
                    "COMPOSITION_DUPLICATE_REFUSED",
                    "COMPOSITION_MISSING_REFUSED",
                    "COMPOSITION_UNFROZEN_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "immutable_process_composition",
                        "requirements": [
                            "exact_port_protocol_checks",
                            "complete_dependency_graph",
                            "freeze_before_dispatch",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares the outer wiring boundary that binds concrete host ports without owning inward semantics.",
                "non_role": [
                    "service_locator_for_domain_code",
                    "dynamic_plugin_loader",
                    "action_license_boundary",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "successful_composition_does_not_activate_all_proposed_contracts",
                ],
                "invariants": [
                    "bindings_are_unique_and_acyclic",
                    "frozen_root_rejects_runtime_registration",
                ],
                "allowed_operations": [
                    "validate_exact_bindings",
                    "freeze_complete_composition",
                    "resolve_declared_host_port",
                ],
                "forbidden_operations": [
                    "dynamic_runtime_registration",
                    "partial_startup",
                    "infer_inward_authority_from_host_binding",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:daemon:v1.0.0",
            title="Bounded Daemon Host",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="DaemonHost",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [
                        "urn:omega:oeos:capability_guard:v1.0.0",
                        "urn:omega:oeos:composition_root:v1.0.0",
                        "urn:omega:oeos:telemetry_sink:v1.0.0",
                        "urn:omega:oeos:worker_host:v1.0.0",
                    ],
                    "proof_obligations": [
                        {
                            "id": "DMN-INV-001",
                            "statement": "A daemon binds only declared listeners after the composition root is complete and frozen.",
                            "verification_status": "open",
                        },
                        {
                            "id": "DMN-INV-002",
                            "statement": "Startup, drain, cancellation, hard-stop, and cleanup deadlines are finite and platform-specific.",
                            "verification_status": "open",
                        },
                        {
                            "id": "DMN-INV-003",
                            "statement": "Health and telemetry surfaces are bounded operational signals and never authoritative evidence.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "DAEMON_BIND_REFUSED",
                        "DAEMON_SHUTDOWN_REFUSED",
                        "DAEMON_STARTUP_REFUSED",
                        "DAEMON_WORKER_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "frozen_daemon_configuration",
                        "type": "urn:omega:oeos:type:frozen_daemon_configuration:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "daemon_lifecycle_result",
                        "type": "urn:omega:oeos:type:daemon_lifecycle_result:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "DAEMON_BIND_REFUSED",
                    "DAEMON_SHUTDOWN_REFUSED",
                    "DAEMON_STARTUP_REFUSED",
                    "DAEMON_WORKER_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "portable_service_host",
                        "requirements": [
                            "bounded_listener_count",
                            "declared_signal_or_service_control_mapping",
                            "bounded_shutdown_sequence",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares a bounded long-running host around a frozen composition root.",
                "non_role": [
                    "background_solver_semantics",
                    "health_based_authority",
                    "worker_result_evaluation",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "liveness_does_not_certify_semantic_correctness",
                ],
                "invariants": [
                    "listener_and_worker_counts_are_bounded",
                    "shutdown_deadlines_are_finite",
                ],
                "allowed_operations": [
                    "start_frozen_service_host",
                    "report_bounded_liveness",
                    "drain_and_stop_service_host",
                ],
                "forbidden_operations": [
                    "dynamic_listener_registration",
                    "unbounded_session_accumulation",
                    "promote_health_status_to_evidence",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:database_adapter:v1.0.0",
            title="Database Host Adapter",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="DatabaseAdapter",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": ["urn:omega:oeos:capability_guard:v1.0.0"],
                    "proof_obligations": [
                        {
                            "id": "DB-INV-001",
                            "statement": "Database operations require exact read or write host permissions scoped to a named resource.",
                            "verification_status": "open",
                        },
                        {
                            "id": "DB-INV-002",
                            "statement": "Parameter binding, transaction, isolation, timeout, and connection ceilings are explicit per adapter profile.",
                            "verification_status": "open",
                        },
                        {
                            "id": "DB-INV-003",
                            "statement": "A failed write transaction rolls back or returns a typed refusal without claiming universal cross-database atomicity.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "DATABASE_CAPABILITY_REFUSED",
                        "DATABASE_QUERY_REFUSED",
                        "DATABASE_TIMEOUT_REFUSED",
                        "DATABASE_TRANSACTION_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "typed_database_request",
                        "type": "urn:omega:oeos:type:typed_database_request:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "bounded_database_result",
                        "type": "urn:omega:oeos:type:bounded_database_result:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "DATABASE_CAPABILITY_REFUSED",
                    "DATABASE_QUERY_REFUSED",
                    "DATABASE_TIMEOUT_REFUSED",
                    "DATABASE_TRANSACTION_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "transactional_database",
                        "requirements": [
                            "parameterized_queries",
                            "bounded_connection_pool",
                            "declared_isolation_level",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares bounded database effects through typed requests and named transactional profiles.",
                "non_role": ["domain_schema_meaning", "query_result_truth", "migration_authority"],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "no_cross_database_atomicity_or_isolation_equivalence_is_claimed",
                ],
                "invariants": [
                    "query_text_and_parameters_are_separate",
                    "connection_and_result_counts_are_bounded",
                ],
                "allowed_operations": [
                    "execute_typed_read",
                    "execute_scoped_transaction",
                    "rollback_failed_transaction",
                ],
                "forbidden_operations": [
                    "interpolate_untrusted_query_text",
                    "bypass_declared_transaction_profile",
                    "promote_query_result_to_fact",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:experience_memory_bridge:v1.0.0",
            title="Redacted Experience Memory Bridge",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="ExperienceMemoryBridge",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [
                        "urn:omega:oeos:artifact_ref:v1.0.0",
                        "urn:omega:oeos:database_adapter:v1.0.0",
                        "urn:omega:oeos:telemetry_sink:v1.0.0",
                    ],
                    "proof_obligations": [
                        {
                            "id": "EMB-INV-001",
                            "statement": "Only verified sealed governed receipts may produce redacted typed experience projections.",
                            "verification_status": "open",
                        },
                        {
                            "id": "EMB-INV-002",
                            "statement": "Disposable indexes are deterministically reproducible from canonical receipts and never become evidence authorities.",
                            "verification_status": "open",
                        },
                        {
                            "id": "EMB-INV-003",
                            "statement": "Retrieved material remains untrusted context and grants no tool, policy, license, or execution authority.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "MEMORY_INDEX_REFUSED",
                        "MEMORY_RECEIPT_REFUSED",
                        "MEMORY_REDACTION_REFUSED",
                        "MEMORY_RETRIEVAL_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "sealed_governed_receipt",
                        "type": "urn:omega:oeos:type:harness_run_receipt:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "memory_index_receipt",
                        "type": "urn:omega:oeos:type:memory_index_receipt:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "MEMORY_INDEX_REFUSED",
                    "MEMORY_RECEIPT_REFUSED",
                    "MEMORY_REDACTION_REFUSED",
                    "MEMORY_RETRIEVAL_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "local_redacted_disposable_index",
                        "requirements": [
                            "canonical_receipt_replay",
                            "deterministic_lexical_and_graph_retrieval",
                            "raw_artifact_exclusion",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares an OEOS adapter from canonical DAG receipts to a disposable redacted retrieval index.",
                "non_role": [
                    "canonical_execution_evidence",
                    "insight_or_skill_admission",
                    "vector_memory_authority",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "retrieval_rank_does_not_establish_truth_or_authority",
                ],
                "invariants": [
                    "raw_prompts_responses_credentials_and_file_contents_are_excluded",
                    "source_and_redaction_profile_digests_bind_every_hit",
                ],
                "allowed_operations": [
                    "ingest_verified_redacted_projection",
                    "rebuild_disposable_index",
                    "retrieve_bounded_untrusted_context",
                ],
                "forbidden_operations": [
                    "ingest_unsealed_or_corrupt_receipt",
                    "store_raw_worker_artifacts_in_index",
                    "self_admit_model_distillation",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:filesystem_adapter:v1.0.0",
            title="Filesystem Host Adapter",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="FileSystemAdapter",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": ["urn:omega:oeos:capability_guard:v1.0.0"],
                    "proof_obligations": [
                        {
                            "id": "FS-INV-001",
                            "statement": "Every operation is scoped to an exact configured root and a matching host capability.",
                            "verification_status": "open",
                        },
                        {
                            "id": "FS-INV-002",
                            "statement": "Static symlink, junction, dangling redirect, and lexical path-escape checks fail closed.",
                            "verification_status": "open",
                        },
                        {
                            "id": "FS-INV-003",
                            "statement": "Atomic write claims are limited to the declared filesystem and platform profile.",
                            "verification_status": "open",
                        },
                        {
                            "id": "FS-INV-004",
                            "statement": "Short reads and writes are handled by checked bounded loops rather than one-call assumptions.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "FILESYSTEM_ATOMICITY_REFUSED",
                        "FILESYSTEM_BOUNDS_REFUSED",
                        "FILESYSTEM_REDIRECT_REFUSED",
                        "FILESYSTEM_SHORT_IO_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "scoped_path_request",
                        "type": "urn:omega:oeos:type:scoped_path_request:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "filesystem_operation_result",
                        "type": "urn:omega:oeos:type:filesystem_result:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "FILESYSTEM_ATOMICITY_REFUSED",
                    "FILESYSTEM_BOUNDS_REFUSED",
                    "FILESYSTEM_REDIRECT_REFUSED",
                    "FILESYSTEM_SHORT_IO_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "windows_filesystem",
                        "requirements": [
                            "junction_and_reparse_point_static_checks",
                            "replace_semantics_declared",
                            "windows_acl_profile_declared",
                        ],
                        "verification_status": "requirements_only",
                    },
                    {
                        "profile": "posix_filesystem",
                        "requirements": [
                            "symlink_static_checks",
                            "rename_and_fsync_semantics_declared",
                            "posix_mode_profile_declared",
                        ],
                        "verification_status": "requirements_only",
                    },
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares bounded filesystem effects beneath inward-facing ports without claiming universal atomicity.",
                "non_role": [
                    "path_policy_authorship",
                    "domain_file_interpretation",
                    "trace_authority",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "static_redirect_checks_do_not_establish_general_toctou_safety",
                    "atomicity_is_not_claimed_across_filesystems_or_platforms",
                ],
                "invariants": [
                    "path_scope_is_checked_before_each_operation",
                    "partial_io_never_returns_as_complete",
                ],
                "allowed_operations": [
                    "read_bounded_bytes",
                    "write_bytes_under_declared_atomic_profile",
                    "create_scoped_directory",
                ],
                "forbidden_operations": [
                    "escape_configured_root",
                    "follow_undeclared_redirect",
                    "report_partial_write_as_complete",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:governed_execution_gateway:v1.0.0",
            title="Governed Agentic Execution Gateway",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="GovernedExecutionGateway",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [
                        "urn:omega:oeos:capability_guard:v1.0.0",
                        "urn:omega:oeos:composition_root:v1.0.0",
                        "urn:omega:oeos:daemon:v1.0.0",
                        "urn:omega:oeos:telemetry_sink:v1.0.0",
                    ],
                    "proof_obligations": [
                        {
                            "id": "GEG-INV-001",
                            "statement": "Every governed host submission binds one exact task envelope, capability snapshot, route plan, policy digest, and repository revision before effects.",
                            "verification_status": "open",
                        },
                        {
                            "id": "GEG-INV-002",
                            "statement": "Skill selection, context binding, invocation, and output use remain distinct evidence events and no later stage is inferred.",
                            "verification_status": "open",
                        },
                        {
                            "id": "GEG-INV-003",
                            "statement": "A terminal outer receipt links exact inner receipts without taking semantic ownership of Woland, OEWAS, or Symbol Game evidence.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "GOVERNED_CONTEXT_REFUSED",
                        "GOVERNED_POLICY_REFUSED",
                        "GOVERNED_ROUTE_REFUSED",
                        "GOVERNED_TASK_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "task_envelope",
                        "type": "urn:omega:oeos:type:task_envelope:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "harness_run_receipt",
                        "type": "urn:omega:oeos:type:harness_run_receipt:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "GOVERNED_CONTEXT_REFUSED",
                    "GOVERNED_POLICY_REFUSED",
                    "GOVERNED_ROUTE_REFUSED",
                    "GOVERNED_TASK_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "local_single_operator_gateway",
                        "requirements": [
                            "deterministic_route_binding",
                            "hash_chained_lifecycle_events",
                            "independently_verified_terminal_receipt",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares the OEOS host gateway for a governed agentic task lifecycle while preserving inward semantic and admission owners.",
                "non_role": [
                    "anti_skill_admission_authority",
                    "inner_dag_semantic_owner",
                    "routing_policy_admission_authority",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "task_completion_does_not_prove_skill_fidelity_without_skill_use_events",
                ],
                "invariants": [
                    "one_task_id_binds_one_hash_chained_lifecycle",
                    "route_and_policy_digests_precede_worker_dispatch",
                ],
                "allowed_operations": [
                    "accept_governed_task_envelope",
                    "coordinate_preflight_execution_and_verification",
                    "seal_non_authoritative_run_receipt",
                ],
                "forbidden_operations": [
                    "admit_routing_or_anti_skill_policy",
                    "infer_unobserved_native_sessions",
                    "promote_inner_receipt_authority",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:io_adapter:v1.0.0",
            title="Bounded Stream Adapter",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="IOAdapter",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": ["urn:omega:oeos:capability_guard:v1.0.0"],
                    "proof_obligations": [
                        {
                            "id": "IO-INV-001",
                            "statement": "Stream reads and writes use bounded checked loops with explicit byte ceilings.",
                            "verification_status": "open",
                        },
                        {
                            "id": "IO-INV-002",
                            "statement": "Text-mode host output has an explicit strict UTF-8 encoding policy.",
                            "verification_status": "open",
                        },
                        {
                            "id": "IO-INV-003",
                            "statement": "Broken, truncated, or timed-out streams return typed refusals and never silent completion.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "STREAM_BOUNDS_REFUSED",
                        "STREAM_ENCODING_REFUSED",
                        "STREAM_SHORT_IO_REFUSED",
                        "STREAM_TIMEOUT_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "bounded_stream_request",
                        "type": "urn:omega:oeos:type:bounded_stream_request:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "exact_stream_result",
                        "type": "urn:omega:oeos:type:exact_stream_result:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "STREAM_BOUNDS_REFUSED",
                    "STREAM_ENCODING_REFUSED",
                    "STREAM_SHORT_IO_REFUSED",
                    "STREAM_TIMEOUT_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "portable_stream_io",
                        "requirements": [
                            "checked_short_io_loops",
                            "strict_utf8_text_mode",
                            "explicit_timeout_policy",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares bounded binary and UTF-8 stream effects without interpreting the payload.",
                "non_role": [
                    "payload_semantics",
                    "authoritative_trace_generation",
                    "evaluator_output",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "non_blocking_behavior_is_limited_to_a_declared_stream_profile",
                ],
                "invariants": [
                    "byte_limits_are_checked_before_buffer_growth",
                    "partial_writes_are_retried_or_refused",
                ],
                "allowed_operations": [
                    "read_bounded_stream",
                    "write_exact_stream_bytes",
                    "flush_and_close_stream",
                ],
                "forbidden_operations": [
                    "unbounded_stream_read",
                    "silent_encoding_replacement",
                    "report_partial_write_as_complete",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:network_adapter:v1.0.0",
            title="Network Host Adapter",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="NetworkAdapter",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": ["urn:omega:oeos:capability_guard:v1.0.0"],
                    "proof_obligations": [
                        {
                            "id": "NET-INV-001",
                            "statement": "Network egress requires an exact host capability naming the destination and operation.",
                            "verification_status": "open",
                        },
                        {
                            "id": "NET-INV-002",
                            "statement": "Connect, read, write, response-size, retry, and total wall-clock ceilings are explicit.",
                            "verification_status": "open",
                        },
                        {
                            "id": "NET-INV-003",
                            "statement": "TLS verification and credential-redaction requirements are bound to the declared transport profile.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "NETWORK_DESTINATION_REFUSED",
                        "NETWORK_RESPONSE_LIMIT_REFUSED",
                        "NETWORK_TIMEOUT_REFUSED",
                        "NETWORK_TLS_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "bounded_network_request",
                        "type": "urn:omega:oeos:type:bounded_network_request:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "bounded_network_response",
                        "type": "urn:omega:oeos:type:bounded_network_response:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "NETWORK_DESTINATION_REFUSED",
                    "NETWORK_RESPONSE_LIMIT_REFUSED",
                    "NETWORK_TIMEOUT_REFUSED",
                    "NETWORK_TLS_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "tls_client",
                        "requirements": [
                            "destination_allowlist",
                            "strict_certificate_validation",
                            "bounded_response_body",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares bounded network effects below a destination-scoped host port.",
                "non_role": ["remote_content_trust", "provider_semantics", "research_admission"],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "successful_transport_does_not_certify_remote_content",
                ],
                "invariants": [
                    "retries_remain_inside_total_request_budget",
                    "response_bytes_are_bounded_before_materialization",
                ],
                "allowed_operations": [
                    "execute_allowlisted_http_request",
                    "execute_allowlisted_rpc_request",
                ],
                "forbidden_operations": [
                    "unrestricted_network_probe",
                    "disable_tls_verification_silently",
                    "expose_unredacted_credentials",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:process_manager:v1.0.0",
            title="Bounded Process Manager",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="ProcessManager",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [
                        "urn:omega:oeos:capability_guard:v1.0.0",
                        "urn:omega:oeos:resource_quota:v1.0.0",
                        "urn:omega:oeos:sandbox:v1.0.0",
                    ],
                    "proof_obligations": [
                        {
                            "id": "PROC-INV-001",
                            "statement": "Process launch binds an exact executable identity, argument vector, environment allowlist, workspace, quota, and sandbox profile.",
                            "verification_status": "open",
                        },
                        {
                            "id": "PROC-INV-002",
                            "statement": "Cancellation has a declared graceful deadline and a declared platform-specific hard-kill deadline.",
                            "verification_status": "open",
                        },
                        {
                            "id": "PROC-INV-003",
                            "statement": "Exit, stdout, stderr, timeout, and termination mode are captured without claiming deterministic process internals.",
                            "verification_status": "open",
                        },
                        {
                            "id": "PROC-INV-004",
                            "statement": "Cleanup failures and orphaned process handles produce typed refusals.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "PROCESS_CANCELLATION_REFUSED",
                        "PROCESS_LAUNCH_REFUSED",
                        "PROCESS_OUTPUT_LIMIT_REFUSED",
                        "PROCESS_TIMEOUT_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "bounded_process_request",
                        "type": "urn:omega:oeos:type:bounded_process_request:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "process_exit_record",
                        "type": "urn:omega:oeos:type:process_exit_record:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "PROCESS_CANCELLATION_REFUSED",
                    "PROCESS_LAUNCH_REFUSED",
                    "PROCESS_OUTPUT_LIMIT_REFUSED",
                    "PROCESS_TIMEOUT_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "windows_process",
                        "requirements": [
                            "job_object_tree_termination",
                            "bounded_graceful_and_hard_kill_deadlines",
                            "checked_pipe_io",
                        ],
                        "verification_status": "requirements_only",
                    },
                    {
                        "profile": "posix_process",
                        "requirements": [
                            "signal_sequence_declared",
                            "bounded_graceful_and_sigkill_deadlines",
                            "checked_pipe_io",
                        ],
                        "verification_status": "requirements_only",
                    },
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares bounded subprocess supervision with platform-specific cancellation behavior.",
                "non_role": ["task_semantics", "solver_evaluation", "policy_judgment"],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "cancellation_is_bounded_not_instantaneous",
                    "sigkill_is_not_a_cross_platform_operation",
                ],
                "invariants": [
                    "hard_kill_deadline_is_finite_and_declared",
                    "output_capture_is_bounded",
                ],
                "allowed_operations": [
                    "spawn_declared_subprocess",
                    "await_bounded_exit",
                    "request_then_force_platform_termination",
                ],
                "forbidden_operations": [
                    "dynamic_executable_injection",
                    "unbounded_output_capture",
                    "report_timeout_as_success",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:resource_quota:v1.0.0",
            title="Resource Quota and Bounding",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="ResourceQuota",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [],
                    "proof_obligations": [
                        {
                            "id": "QTA-INV-001",
                            "statement": "Every admitted host task binds positive ceilings for bytes, artifacts, steps, and wall-clock duration.",
                            "verification_status": "open",
                        },
                        {
                            "id": "QTA-INV-002",
                            "statement": "A quota breach yields a typed refusal and never a caller-authored success value.",
                            "verification_status": "open",
                        },
                        {
                            "id": "QTA-INV-003",
                            "statement": "Quota accounting is monotone during one run and cannot be replenished by task code.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "ARTIFACT_QUOTA_EXCEEDED",
                        "BYTE_QUOTA_EXCEEDED",
                        "STEP_QUOTA_EXCEEDED",
                        "WALL_CLOCK_QUOTA_EXCEEDED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "quota_limits",
                        "type": "urn:omega:oeos:type:resource_quota:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "quota_accounting_snapshot",
                        "type": "urn:omega:oeos:type:quota_accounting_snapshot:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "ARTIFACT_QUOTA_EXCEEDED",
                    "BYTE_QUOTA_EXCEEDED",
                    "STEP_QUOTA_EXCEEDED",
                    "WALL_CLOCK_QUOTA_EXCEEDED",
                ],
                "platform_requirements": [
                    {
                        "profile": "portable_accounting",
                        "requirements": [
                            "monotonic_clock_source_declared",
                            "safe_integer_counters",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares bounded resource accounting for host work without interpreting the work's mathematical meaning.",
                "non_role": ["search_strategy", "solver_fuel_semantics", "license_granting"],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "host_step_count_is_not_a_mathematical_complexity_proof",
                ],
                "invariants": [
                    "all_counters_are_bounded_safe_integers",
                    "elapsed_time_is_not_part_of_semantic_identity",
                ],
                "allowed_operations": [
                    "bind_quota_to_host_request",
                    "consume_declared_host_budget",
                ],
                "forbidden_operations": [
                    "replenish_quota_from_task_code",
                    "convert_quota_to_authority",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:sandbox:v1.0.0",
            title="Platform-Scoped Execution Sandbox",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="Sandbox",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [
                        "urn:omega:oeos:capability_guard:v1.0.0",
                        "urn:omega:oeos:filesystem_adapter:v1.0.0",
                    ],
                    "proof_obligations": [
                        {
                            "id": "SBX-INV-001",
                            "statement": "Windows, POSIX, and container isolation requirements are separate named profiles.",
                            "verification_status": "open",
                        },
                        {
                            "id": "SBX-INV-002",
                            "statement": "Environment, credential, workspace, filesystem, and network rules are explicit for each profile.",
                            "verification_status": "open",
                        },
                        {
                            "id": "SBX-INV-003",
                            "statement": "Cleanup and redirect checks report their static and TOCTOU ceilings without claiming universal breakout prevention.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "SANDBOX_CLEANUP_REFUSED",
                        "SANDBOX_NETWORK_REFUSED",
                        "SANDBOX_PROFILE_REFUSED",
                        "SANDBOX_REDIRECT_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "sandbox_profile_request",
                        "type": "urn:omega:oeos:type:sandbox_profile_request:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "sandbox_handle",
                        "type": "urn:omega:oeos:type:sandbox_handle:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "SANDBOX_CLEANUP_REFUSED",
                    "SANDBOX_NETWORK_REFUSED",
                    "SANDBOX_PROFILE_REFUSED",
                    "SANDBOX_REDIRECT_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "windows_job_object",
                        "requirements": [
                            "job_object_limits",
                            "restricted_token_profile",
                            "junction_and_reparse_point_static_checks",
                        ],
                        "verification_status": "requirements_only",
                    },
                    {
                        "profile": "posix_namespace",
                        "requirements": [
                            "namespace_or_equivalent_isolation",
                            "privilege_drop_profile",
                            "symlink_static_checks",
                        ],
                        "verification_status": "requirements_only",
                    },
                    {
                        "profile": "container_runtime",
                        "requirements": [
                            "pinned_runtime_profile",
                            "network_and_mount_policy",
                            "credential_scrubbing",
                        ],
                        "verification_status": "requirements_only",
                    },
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares platform-specific containment requirements without claiming one universal sandbox guarantee.",
                "non_role": [
                    "payload_safety_certification",
                    "process_policy_authorship",
                    "network_admission",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "no_profile_claims_absolute_process_or_sandbox_escape_impossibility",
                    "static_redirect_checks_do_not_establish_general_toctou_safety",
                ],
                "invariants": [
                    "requested_profile_must_name_one_verified_implementation",
                    "undeclared_host_access_fails_closed",
                ],
                "allowed_operations": [
                    "create_profile_scoped_workspace",
                    "bind_declared_process_containment",
                    "destroy_scoped_workspace",
                ],
                "forbidden_operations": [
                    "claim_cross_platform_equivalence_without_evidence",
                    "inherit_undeclared_host_credentials",
                    "follow_undeclared_redirect",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:solver_arena_policy_bridge:v1.0.0",
            title="Solver Arena Policy Bridge",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="SolverArenaPolicyBridge",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [
                        "urn:omega:oeos:experience_memory_bridge:v1.0.0",
                        "urn:omega:oeos:worker_host:v1.0.0",
                    ],
                    "proof_obligations": [
                        {
                            "id": "SAP-INV-001",
                            "statement": "Every competitor and corpus case binds exact implementation, lineage, route, budget, memory, and anti-skill digests.",
                            "verification_status": "open",
                        },
                        {
                            "id": "SAP-INV-002",
                            "statement": "Holdout scoring uses independent deterministic tests and mutation-sensitive gates rather than an LLM judge.",
                            "verification_status": "open",
                        },
                        {
                            "id": "SAP-INV-003",
                            "statement": "Arena output remains a proposal until a human admits one exact scoped and expiring policy digest.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "ARENA_CORPUS_REFUSED",
                        "ARENA_EVIDENCE_REFUSED",
                        "ARENA_POLICY_REFUSED",
                        "ARENA_TRIAL_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "frozen_arena_trial",
                        "type": "urn:omega:oeos:type:frozen_arena_trial:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "routing_policy_proposal",
                        "type": "urn:omega:oeos:type:routing_policy_proposal:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "ARENA_CORPUS_REFUSED",
                    "ARENA_EVIDENCE_REFUSED",
                    "ARENA_POLICY_REFUSED",
                    "ARENA_TRIAL_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "local_frozen_solver_arena",
                        "requirements": [
                            "lineage_disjoint_holdout_manifest",
                            "independent_replayable_scorer",
                            "exact_human_policy_admission",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares the OEOS host bridge into AG Arena trials and exact routing-policy proposals without owning evaluation or admission semantics.",
                "non_role": [
                    "arena_evaluation_authority",
                    "autonomous_policy_promoter",
                    "online_learning_controller",
                ],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "a_pareto_scorecard_does_not_admit_a_runtime_policy",
                ],
                "invariants": [
                    "holdout_cases_never_enter_memory_or_training_projection",
                    "proposed_routes_cannot_widen_eligibility",
                ],
                "allowed_operations": [
                    "dispatch_isolated_arena_trial",
                    "record_independent_trial_receipt",
                    "emit_exact_policy_proposal",
                ],
                "forbidden_operations": [
                    "self_admit_policy_or_candidate",
                    "use_llm_judgment_as_success_oracle",
                    "update_runtime_policy_online",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:telemetry_sink:v1.0.0",
            title="Non-Authoritative Telemetry Sink",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="TelemetrySink",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [],
                    "proof_obligations": [
                        {
                            "id": "TLM-INV-001",
                            "statement": "Telemetry buffers, field sizes, and export work are bounded by a declared profile.",
                            "verification_status": "open",
                        },
                        {
                            "id": "TLM-INV-002",
                            "statement": "Telemetry failure is non-authoritative and does not change mathematical, evaluator, licensing, or Engine outcomes.",
                            "verification_status": "open",
                        },
                        {
                            "id": "TLM-INV-003",
                            "statement": "Redaction and payload-exclusion policies are explicit and independently tested.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "TELEMETRY_BOUNDS_REFUSED",
                        "TELEMETRY_EXPORT_REFUSED",
                        "TELEMETRY_REDACTION_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "bounded_telemetry_event",
                        "type": "urn:omega:oeos:type:bounded_telemetry_event:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "telemetry_delivery_status",
                        "type": "urn:omega:oeos:type:telemetry_delivery_status:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "TELEMETRY_BOUNDS_REFUSED",
                    "TELEMETRY_EXPORT_REFUSED",
                    "TELEMETRY_REDACTION_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "bounded_non_blocking_buffer",
                        "requirements": [
                            "finite_ring_buffer",
                            "bounded_export_deadline",
                            "drop_policy_declared",
                        ],
                        "verification_status": "requirements_only",
                    }
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares bounded operational observability separate from authoritative trace artifacts.",
                "non_role": ["authoritative_trace", "decision_input", "control_flow_policy"],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "telemetry_is_not_claimed_zero_cost",
                    "telemetry_delivery_is_not_authoritative_evidence",
                ],
                "invariants": [
                    "emission_work_is_bounded_by_profile",
                    "dropped_telemetry_never_changes_run_semantics",
                ],
                "allowed_operations": [
                    "enqueue_bounded_telemetry",
                    "export_bounded_telemetry_batch",
                ],
                "forbidden_operations": [
                    "drive_control_flow_from_telemetry",
                    "store_unredacted_credentials",
                    "claim_telemetry_as_trace_receipt",
                ],
            },
        ),
        Contract(
            contract_id="urn:omega:oeos:worker_host:v1.0.0",
            title="Bounded Worker Host",
            kind="host_contract",
            status="proposed",
            layer="09_host",
            role="WorkerHost",
            descriptor={
                "authority_effect": "none",
                "evidence_ceiling": "RequirementsOnly",
                "runtime_enforcement": False,
                "customer_claim_allowed": False,
                "dependencies": {
                    "contracts": [
                        "urn:omega:oeos:process_manager:v1.0.0",
                        "urn:omega:oeos:resource_quota:v1.0.0",
                    ],
                    "proof_obligations": [
                        {
                            "id": "WRK-INV-001",
                            "statement": "Active workers and queued tasks remain within declared finite bounds.",
                            "verification_status": "open",
                        },
                        {
                            "id": "WRK-INV-002",
                            "statement": "Backpressure refuses excess work rather than silently dropping or accumulating it.",
                            "verification_status": "open",
                        },
                        {
                            "id": "WRK-INV-003",
                            "statement": "Thread and process worker profiles state their different memory and fault-isolation ceilings.",
                            "verification_status": "open",
                        },
                    ],
                },
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "WORKER_BACKPRESSURE_REFUSED",
                        "WORKER_POOL_REFUSED",
                        "WORKER_PROFILE_REFUSED",
                        "WORKER_TASK_REFUSED",
                    ]
                },
                "operator_classes": {"may_support": [], "must_not_self_assign": True},
            },
            relationships={
                "abstract": False,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_host_contract:v1.0.0",
                ],
            },
            requirements={
                "inputs": [
                    {
                        "name": "frozen_host_task_request",
                        "type": "urn:omega:oeos:type:host_task_request:v1.0.0",
                        "required": True,
                    }
                ],
                "outputs": [
                    {
                        "name": "bounded_worker_result",
                        "type": "urn:omega:oeos:type:bounded_worker_result:v1.0.0",
                        "required": True,
                    }
                ],
                "typed_refusals": [
                    "WORKER_BACKPRESSURE_REFUSED",
                    "WORKER_POOL_REFUSED",
                    "WORKER_PROFILE_REFUSED",
                    "WORKER_TASK_REFUSED",
                ],
                "platform_requirements": [
                    {
                        "profile": "thread_worker",
                        "requirements": [
                            "bounded_queue",
                            "shared_memory_is_explicitly_possible",
                            "cooperative_cancellation",
                        ],
                        "verification_status": "requirements_only",
                    },
                    {
                        "profile": "process_worker",
                        "requirements": [
                            "bounded_queue",
                            "process_manager_delegation",
                            "serialized_task_boundary",
                        ],
                        "verification_status": "requirements_only",
                    },
                ],
                "evidence_ceiling": "RequirementsOnly",
            },
            doctrine={
                "summary": "Declares bounded dispatch and backpressure without conflating thread workers with process isolation.",
                "non_role": ["task_registration", "candidate_ranking", "functional_aggregation"],
                "nonclaims": [
                    "does_not_create_mathematical_facts_or_witnesses",
                    "does_not_issue_action_licenses",
                    "does_not_authorize_engine_state_transitions",
                    "thread_workers_do_not_claim_absence_of_shared_memory",
                ],
                "invariants": [
                    "queue_and_active_worker_counts_are_bounded",
                    "task_failures_are_explicit_results_or_refusals",
                ],
                "allowed_operations": [
                    "dispatch_frozen_task",
                    "apply_queue_backpressure",
                    "drain_bounded_worker_pool",
                ],
                "forbidden_operations": [
                    "accept_arbitrary_callable",
                    "unbounded_queue_growth",
                    "claim_thread_process_equivalence",
                ],
            },
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:base_legacy_contract",
            name="Abstract Legacy Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active",
            authority_effect="none",
            relationships={
                "abstract": True,
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_contract:v1.0.0",
                ],
            },
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:cas_storage:v2.0.0",
            title="Content-Addressable Storage (CAS)",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Immutable blob storage indexed by SHA-256 content hashes with atomic write and verification.",
                "invariants": [
                    "Blobs are indexed strictly by SHA-256 digest.",
                    "Duplicate writes are idempotent and return existing digest.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "CasStorageCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:constructor",
            name="Constructor Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="partially_enforced",
            description="Constructors are deterministic admission-boundary builders. They ingest raw, unstructured, heterogeneous, or external material and either reject it with a typed construction failure or produce an immutable admitted Carrier, Obstruction, Packet, or other declared Omega Engine structure. Constructors do not evaluate, certify, authorize, terminalize, repair, search, rank, lift, or compute canonical functionals.\n",
            layer="OS",
            module_path="constructors",
            governs=["constructors/**", "adapters/constructors/**", "omega_*/*constructor*.rs"],
            does_not_govern=[
                "operators/lambdas/**",
                "operators/reducers/**",
                "operators/transforms/**",
                "omega_functional/**",
                "omega_homological/**",
                "omega_lifts/**",
                "omega_certifiers/**",
                "omega_replay/**",
                "omega_id_run/**",
                "omega_pipeline/**",
                "omega_engines/**",
            ],
            claims=[
                {
                    "id": "OP-CONSTRUCTOR",
                    "description": "Constructor output must be an admitted typed structure or a typed failure.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "OP-CONSTRUCTOR-RAW-QUARANTINE",
                    "description": "Raw input remains untrusted until constructor admission succeeds.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "OP-CONSTRUCTOR-NO-AUTH",
                    "description": "Construction/admission does not mint authority.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "certify": "forbidden",
                "repair": "forbidden",
                "lift": "forbidden",
                "search": "forbidden",
                "rank": "forbidden",
                "runtime_orchestration": "forbidden",
                "side_effects": "forbidden_except_declared_hashing_or_parsing",
                "deterministic": True,
                "typed_failure_required": True,
                "admitted_output_required": True,
                "raw_input_quarantine_required": True,
            },
            allowed=[
                "parse raw input",
                "normalize representation into a declared canonical form",
                "validate schema and dimensions",
                "validate finite carrier membership",
                "validate decidable typing/admission predicates",
                "attach source provenance",
                "attach content hashes",
                "return admitted immutable structure",
                "return typed construction failure",
            ],
            forbidden=[
                "compute Φ₁",
                "compute Γ₂",
                "compute R_cl",
                "compute Ξ",
                "classify trichotomy",
                "mint CertifiedAuthority",
                "call CertifiedAuthority::certify",
                "call authority_from_outcome_f13",
                "call terminalize",
                "emit AuthorityEffect::Authorize",
                "perform repair",
                "generate lift candidates",
                "rank candidate states",
                "execute operators",
                "orchestrate engines",
                "hide lossy coercion",
                "silently enlarge carrier",
                "accept malformed finite complexes",
                "accept non-finite numeric values",
                "return opaque string-only failure",
                "return None as failure",
            ],
            output_shape={
                "preferred": "Result<Admitted<T>, ConstructionFailure>",
                "admitted_wrapper_required": True,
                "raw_output_forbidden": True,
            },
            failure_shape={
                "enum": "ConstructionFailure",
                "required_variants": [
                    "MalformedInput",
                    "SchemaViolation",
                    "CarrierAdmissionFailure",
                    "DimensionMismatch",
                    "NonFiniteInput",
                    "UndeclaredCoercion",
                    "UnsupportedRepresentation",
                    "HashMismatch",
                    "ProvenanceMissing",
                ],
            },
            validator_requirements={
                "forbidden_substrings": [
                    "CertifiedAuthority",
                    "authority_from_outcome_f13",
                    "terminalize",
                    "mint_authority",
                    "Phi1Functional",
                    "Gamma2Functional",
                    "XiFunctional",
                    "classify_exact",
                    "ExactRepair",
                    "AuthorityEffect::Authorize",
                    "unwrap()",
                    "expect(",
                ],
                "required_patterns": ["Result<", "ConstructionFailure"],
                "required_tests": [
                    "constructor_rejects_malformed_input",
                    "constructor_rejects_non_finite_input",
                    "constructor_rejects_dimension_mismatch",
                    "constructor_outputs_admitted_structure",
                    "constructor_does_not_mint_authority",
                    "constructor_does_not_compute_functionals",
                ],
            },
            lean_obligations=[
                {
                    "id": "CON-L0",
                    "theorem": "Constructor admission produces an object satisfying declared carrier predicates.",
                    "status": "needed",
                },
                {
                    "id": "CON-L1",
                    "theorem": "Rejected raw input cannot enter admitted operator execution.",
                    "status": "needed",
                },
                {
                    "id": "CON-L2",
                    "theorem": "Construction/admission does not imply authority.",
                    "status": "needed",
                },
                {
                    "id": "CON-L3",
                    "theorem": "Constructor normalization preserves declared structural invariants.",
                    "status": "needed",
                },
            ],
            notes=[
                "Constructors are admission-boundary builders, not Operators in the strict admitted-input sense.",
                "A constructor may create an admitted object, but it may not certify that the object is true, repaired, authoritative, or optimal.",
                "Lossy coercions must be explicit and reflected in typed output or typed failure.",
                "If construction requires carrier enlargement from an already-admitted object, that is a MetaLift or lift operation, not a constructor.",
            ],
            relationships={
                "extends": ["urn:omega:governance:base_contract:v1.0.0", "os:base_legacy_contract"]
            },
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:decoder",
            name="Decoder Operator Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="enforced",
            description="A Decoder is a deterministic, stateless representation boundary operator that reconstructs a structured State/Carrier from a constrained representation space strictly within the bounds permitted by attached EncodingEvidence. It maps a representation back to an admitted target schema, verifying representation invariants and emitting typed decoding failures upon out-of-distribution, truncated, or invalid inputs. A Decoder does not fabricate missing data, evaluate functionals, search, rank, certify, authorize transitions, or mutate runtime state.\n",
            layer="OS",
            module_path="operators::decoder",
            governs=["operators/decoders/**", "operators/decoder/**"],
            does_not_govern=[
                "operators/encoders/**",
                "constructors/**",
                "generators/**",
                "operators/lambdas/**",
                "operators/reducers/**",
                "operators/transforms/**",
                "omega_functional/**",
                "omega_homological/**",
                "omega_lifts/**",
                "omega_certifiers/**",
                "omega_replay/**",
                "omega_id_run/**",
                "omega_pipeline/**",
                "omega_engines/**",
                "meta/**",
            ],
            claims=[
                {
                    "id": "OP-DEC-001",
                    "description": "Decoder bounded reconstruction theorem: reconstruction is strictly constrained by provided representation evidence.",
                    "status": "active",
                    "provenance": "Decoder OS Doctrine",
                },
                {
                    "id": "OP-DEC-002",
                    "description": "Decoder determinism: decoding identical representation tokens under identical parameters yields identical reconstructed carrier state.",
                    "status": "active",
                    "provenance": "Decoder OS Doctrine",
                },
                {
                    "id": "OP-DEC-003",
                    "description": "Decoder fail-closed law: unrepresentable, corrupt, or unsupported encodings fail closed with typed DecodingFailure.",
                    "status": "active",
                    "provenance": "Decoder OS Doctrine",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "certify": "forbidden",
                "fabrication_forbidden": True,
                "carrier_enlargement": "forbidden",
                "hidden_lift": "forbidden",
                "search": "forbidden",
                "rank": "forbidden",
                "runtime_orchestration": "forbidden",
                "side_effects": "forbidden",
                "deterministic": True,
                "stateless": True,
                "unary": True,
                "typed_failure_required": True,
            },
            allowed=[
                "read constrained representation bytes / tensors / tokens",
                "verify encoding evidence headers and schema compatibility",
                "reconstruct structured target state within declared bounds",
                "return typed reconstruction output",
                "return typed decoding failure",
            ],
            forbidden=[
                "compute Φ₁",
                "compute Γ₂",
                "compute R_cl",
                "compute Ξ",
                "mint CertifiedAuthority",
                "emit ActionLicense",
                "hallucinate or fabricate ungrounded invariants",
                "upgrade evidence authority to fact or certificate",
                "mutate runtime state",
            ],
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0", "os:operator"]},
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:encoder",
            name="Encoder Operator Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="enforced",
            description="An Encoder is a deterministic, stateless representation boundary operator that embeds an admitted high-dimensional or structured State/Carrier into a constrained target representation space (e.g. latent vector, token sequence, sparse cochain basis). It computes an explicit structural encoding and emits an EncodingEvidenceEnvelope without claiming losslessness or minting authority. An Encoder does not evaluate functionals, search, rank, decode, certify, authorize transitions, or mutate runtime state.\n",
            layer="OS",
            module_path="operators::encoder",
            governs=["operators/encoders/**", "operators/encoder/**"],
            does_not_govern=[
                "operators/decoders/**",
                "constructors/**",
                "generators/**",
                "operators/lambdas/**",
                "operators/reducers/**",
                "operators/transforms/**",
                "omega_functional/**",
                "omega_homological/**",
                "omega_lifts/**",
                "omega_certifiers/**",
                "omega_replay/**",
                "omega_id_run/**",
                "omega_pipeline/**",
                "omega_engines/**",
                "meta/**",
            ],
            claims=[
                {
                    "id": "OP-ENC-001",
                    "description": "Encoder determinism theorem: identical input state and parameters yield bit-identical encoded representations.",
                    "status": "active",
                    "provenance": "Encoder OS Doctrine",
                },
                {
                    "id": "OP-ENC-002",
                    "description": "Encoder domain containment: encoding operates only over admitted carrier structures and emits typed representation artifacts.",
                    "status": "active",
                    "provenance": "Encoder OS Doctrine",
                },
                {
                    "id": "OP-ENC-003",
                    "description": "Encoder evidence ceiling: encoding produces EvidenceOnly artifacts; encoding cannot emit validation or truth certificates.",
                    "status": "active",
                    "provenance": "Encoder OS Doctrine",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "certify": "forbidden",
                "carrier_enlargement": "forbidden",
                "hidden_lift": "forbidden",
                "search": "forbidden",
                "rank": "forbidden",
                "runtime_orchestration": "forbidden",
                "side_effects": "forbidden",
                "deterministic": True,
                "stateless": True,
                "unary": True,
                "typed_failure_required": True,
                "encoding_evidence_allowed": True,
                "encoding_certificate_forbidden": True,
            },
            allowed=[
                "read admitted immutable state",
                "map structured state into declared target representation space",
                "attach encoding metadata and dimension bounds",
                "emit EncodingEvidenceEnvelope",
                "return typed encoding failure",
            ],
            forbidden=[
                "compute Φ₁",
                "compute Γ₂",
                "compute R_cl",
                "compute Ξ",
                "mint CertifiedAuthority",
                "emit ActionLicense",
                "claim exact losslessness without external isometric proof witness",
                "decode or reconstruct pre-state",
                "perform candidate search",
                "mutate runtime state",
            ],
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0", "os:operator"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:event_bus:v2.0.0",
            title="In-Memory Event Bus & Message Dispatcher",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "In-memory pub/sub message dispatcher with backpressure, ring buffering, and zero dropped events.",
                "invariants": [
                    "Event dispatching preserves publication order.",
                    "Subscribers execute asynchronously without blocking publisher.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "EventBusCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:generator",
            name="Generator Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="partially_enforced",
            description="Generators are deterministic proposal mechanisms. They apply a declared syntactic, algebraic, structural, or topological proposal rule to an existing admitted Operator, Carrier, Obstruction, Packet, or Trace and emit detached candidate representations. A Generator does not execute an Engine state transition, does not accept or rank candidates, does not certify, does not authorize, does not terminalize, and does not compute canonical functionals.\n",
            layer="OS",
            module_path="generators",
            governs=["generators/**", "operators/generators/**", "omega_*/*generator*.rs"],
            does_not_govern=[
                "operators/lambdas/**",
                "operators/reducers/**",
                "operators/transforms/**",
                "omega_functional/**",
                "omega_homological/**",
                "omega_lifts/**",
                "omega_certifiers/**",
                "omega_replay/**",
                "omega_id_run/**",
                "omega_pipeline/**",
                "omega_engines/**",
                "meta/**",
            ],
            claims=[
                {
                    "id": "OP-GENERATOR",
                    "description": "A Generator only proposes detached candidates and never executes an Engine state transformation.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "OP-GENERATOR-DETACHED",
                    "description": "Generated candidates are detached proposals, not admitted runtime state changes.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "OP-GENERATOR-NO-EVAL",
                    "description": "A Generator does not rank, score, accept, reject, or select candidates.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "OP-GENERATOR-NO-AUTH",
                    "description": "Generation does not mint authority, closure, repair, or lift license.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "OP-GENERATOR-NO-OPERAD-CLAIM",
                    "description": "A Generator may emit operator-shaped candidates but does not prove operad closure or generativity.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "certify": "forbidden",
                "execute": "forbidden",
                "accept_candidate": "forbidden",
                "rank_candidate": "forbidden",
                "search": "forbidden_except_declared_finite_enumeration",
                "runtime_orchestration": "forbidden",
                "side_effects": "forbidden",
                "deterministic": True,
                "stateless": True,
                "typed_failure_required": True,
                "detached_output_required": True,
            },
            allowed=[
                "read admitted immutable input",
                "apply one declared proposal rule",
                "emit detached candidate",
                "emit finite deterministic candidate set if bounded and declared",
                "attach proposal provenance",
                "attach precondition notes",
                "attach non-authoritative local metadata",
                "return typed generation failure",
            ],
            forbidden=[
                "compute Φ₁",
                "compute Γ₂",
                "compute R_cl",
                "compute Ξ",
                "classify trichotomy",
                "mint CertifiedAuthority",
                "call CertifiedAuthority::certify",
                "call authority_from_outcome_f13",
                "call terminalize",
                "emit AuthorityEffect::Authorize",
                "execute candidate",
                "admit candidate as state",
                "mark candidate as accepted",
                "rank candidate alternatives",
                "score candidate alternatives with canonical functionals",
                "perform adaptive search",
                "iterate until convergence",
                "perform MCTS",
                "mutate carrier in place",
                "hide carrier enlargement",
                "declare lift success",
                "declare repair success",
                "declare operad closure",
                "claim generated operators compose unless executable composition law exists",
                "return opaque string-only failure",
                "return None as failure",
            ],
            candidate_shape={
                "preferred": "Result<GeneratedCandidate<T>, GenerationFailure>",
                "detached_wrapper_required": True,
                "admitted_state_output_forbidden": True,
                "candidate_must_include": [
                    "source_ref",
                    "generator_id",
                    "proposal_rule_id",
                    "candidate_kind",
                    "declared_preconditions",
                    "authority_effect_none",
                ],
            },
            candidate_kinds={
                "allowed": [
                    "SameCarrierCandidate",
                    "OperatorCandidate",
                    "ReducerCandidate",
                    "LambdaCandidate",
                    "TransformCandidate",
                    "AdapterCandidate",
                    "LiftCandidateDetached",
                ],
                "notes": [
                    "LiftCandidateDetached is only a proposal. Execution belongs to omega_lifts or Engine under explicit lift law.",
                    "OperatorCandidate is not admitted until registry validation succeeds.",
                ],
            },
            failure_shape={
                "enum": "GenerationFailure",
                "required_variants": [
                    "OutsideAdmissibleDomain",
                    "UnsupportedInputKind",
                    "ProposalRuleNotApplicable",
                    "FiniteEnumerationBoundExceeded",
                    "CarrierChangeNotDeclared",
                    "InvariantPreconditionMissing",
                    "MalformedCandidate",
                    "NonFiniteInput",
                ],
            },
            composition_and_operad_firewall={
                "closure_claim_status": "not_proven",
                "generativity_claim_status": "not_proven",
                "executable_apply_required_for_operator_claim": True,
                "notes": [
                    "A generator tape is evidence of proposal history, not executable operad composition.",
                    "String labels are not operators.",
                    "Generated candidates must pass registry/admission before execution.",
                    "Obstruction management may motivate generators, but this contract does not assert that generators arise from obstruction management.",
                ],
            },
            validator_requirements={
                "forbidden_substrings": [
                    "CertifiedAuthority",
                    "authority_from_outcome_f13",
                    "terminalize",
                    "mint_authority",
                    "Phi1Functional",
                    "Gamma2Functional",
                    "XiFunctional",
                    "classify_exact",
                    "ExactRepair",
                    "AuthorityEffect::Authorize",
                    "Accepted",
                    "accept_candidate",
                    "rank_candidates",
                    "score_candidates",
                    "while ",
                    "loop ",
                    "thread_rng",
                    "rand::",
                    "unwrap()",
                    "expect(",
                ],
                "required_patterns": ["Result<", "GenerationFailure", "GeneratedCandidate"],
                "required_tests": [
                    "generator_is_deterministic",
                    "generator_outputs_detached_candidate",
                    "generator_does_not_execute_candidate",
                    "generator_does_not_mint_authority",
                    "generator_does_not_compute_functionals",
                    "generator_rejects_undeclared_carrier_change",
                    "generator_finite_enumeration_is_bounded",
                ],
            },
            lean_obligations=[
                {
                    "id": "GEN-L0",
                    "theorem": "Generation produces detached candidates, not state transitions.",
                    "status": "needed",
                },
                {
                    "id": "GEN-L1",
                    "theorem": "Generation does not imply candidate admissibility.",
                    "status": "needed",
                },
                {
                    "id": "GEN-L2",
                    "theorem": "Generation does not imply lift license, repair, closure, or authority.",
                    "status": "needed",
                },
                {
                    "id": "GEN-L3",
                    "theorem": "Finite declared enumeration terminates and preserves candidate detachment.",
                    "status": "needed",
                },
                {
                    "id": "GEN-L4",
                    "theorem": "Operator-shaped candidate requires registry admission before execution.",
                    "status": "needed",
                },
                {
                    "id": "GEN-L5",
                    "theorem": "Generator tape is not executable composition without typed apply and composition law.",
                    "status": "needed",
                },
            ],
            notes=[
                "Generators are proposal boundaries, not Engines.",
                "Generators are not Evaluators.",
                "Generators are not Certifiers.",
                "Generators are not proof that operads arise from obstruction management.",
                "If a generator grows carrier structure, its output must be a detached LiftCandidate, not an executed lift.",
            ],
            relationships={
                "extends": ["urn:omega:governance:base_contract:v1.0.0", "os:base_legacy_contract"]
            },
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:ipc_channel:v2.0.0",
            title="Typed IPC Socket & Channel Protocol",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Typed inter-process communication socket protocol with exact packet envelope verification.",
                "invariants": [
                    "IPC messages must match declared packet contracts.",
                    "Corrupted or uncontracted payloads are dropped.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "IpcChannelCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:lambda",
            name="Lambda Operator Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="enforced",
            description="A LambdaOp is a deterministic, stateless, unary internal-descent morphism over admitted BaseType states. It maps S -> T without carrier enlargement, preserves declared invariants, and requires an external Phi-witness establishing Phi_after <= Phi_before for admission. A Lambda does not compute canonical functionals, search, rank, repair, lift, terminalize, authorize, orchestrate, or mutate state.\n",
            layer="OS",
            module_path="operators::lambda",
            governs=["operators/lambdas/**", "operators/lambda/**"],
            does_not_govern=[
                "constructors/**",
                "generators/**",
                "operators/reducers/**",
                "operators/transforms/**",
                "omega_functional/**",
                "omega_homological/**",
                "omega_lifts/**",
                "omega_certifiers/**",
                "omega_replay/**",
                "omega_id_run/**",
                "omega_pipeline/**",
                "omega_engines/**",
                "meta/**",
            ],
            claims=[
                {
                    "id": "OP-L1",
                    "description": "Lambda no-hidden-lift theorem: same carrier family; carrier growth implies MetaLift or explicit Lift, not Lambda.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L1",
                },
                {
                    "id": "OP-L2",
                    "description": "Lambda Phi non-increase theorem: every admitted Lambda requires a valid LambdaWitness establishing externally measured Phi_after <= Phi_before.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L2",
                },
                {
                    "id": "OP-L7",
                    "description": "Engine-only loop theorem: operators are single-step; repeated execution belongs to Pipeline/Runner trace.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L7",
                },
                {
                    "id": "OP-LAMBDA-NO-AUTH",
                    "description": "Lambda execution and Lambda composition cannot mint authority.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "certify": "forbidden",
                "carrier_enlargement": "forbidden",
                "hidden_lift": "forbidden",
                "search": "forbidden",
                "rank": "forbidden",
                "runtime_orchestration": "forbidden",
                "side_effects": "forbidden",
                "phi_nonincrease_required": True,
                "witness_required_for_admission": True,
                "deterministic": True,
                "stateless": True,
                "unary": True,
                "single_step": True,
                "typed_failure_required": True,
                "admitted_input_required": True,
            },
            phi_law={
                "operator_may_compute_phi": False,
                "phi_nonincrease_required": True,
                "relation": "Phi(output) <= Phi(input)",
                "witness_source": "LambdaWitness",
                "admission_requires": [
                    "valid LambdaWitness establishing Phi(output) <= Phi(input)"
                ],
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0", "os:operator"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:memory_buffer_cache:v2.0.0",
            title="Memory Buffer Cache & Ring Allocator",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Ring-buffer memory allocator tracking byte-level budgets with zero leak guarantees.",
                "invariants": [
                    "Allocations enforce maximum byte quota limits.",
                    "Released buffers are zeroed and recycled.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {
                    "carrier_type": "MemoryBufferCacheCarrier",
                    "operations": [],
                },
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:meta",
            name="Meta Contract",
            version="1.1.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="partially_enforced",
            description="Meta is the stateless deterministic higher-order planner that consumes externally produced measurements (M) and judgments (J) plus the admitted operator ecology (O) and trace/fixed-point history (H), and returns a detached lawful next-morphism selection (OperatorSelection), an explicit regime-lift proposal (MetaLiftPlan), or typed no-continuation (NoLawfulContinuation). Formally, M: (S, J, O, H) -> Plan(O) | MetaLiftPlan | Refusal. It acts as a higher-order 2-morphism (O_i ==> O_j or C_n ==> MetaLiftPlan(C_{n+1})) by applying declared higher-order MetaRules over admitted operators. It never measures, computes canonical functionals, evaluates evidence, executes operators, mutates carrier state, licenses, certifies, or terminalizes.\n",
            layer="OS",
            module_path="meta",
            governs=["meta/**", "operator/meta/**", "omega_*/*meta*.rs"],
            does_not_govern=[
                "operator/lambda/**",
                "operator/reducer/**",
                "operator/transform/**",
                "generator/**",
                "constructor/**",
                "functional/**",
                "homological/**",
                "lift/**",
                "certifier/**",
                "replay/**",
                "id_run/**",
                "pipeline/**",
                "engines/**",
            ],
            claims=[
                {
                    "id": "OP-L0-META",
                    "description": "Meta is a deterministic, read-only higher-order planning layer over admitted operator descriptors, immutable measurements, evaluation judgments, traces, and carrier descriptions. It selects a lawful next Operator, proposes an explicit MetaLiftPlan, or returns typed no-continuation. It does not execute, measure, evaluate evidence, or orchestrate runtime control flow.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "META-NO-EXECUTION",
                    "description": "Meta emits judgments or plans; it does not execute operators, engines, repairs, or lifts.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "META-LIFT-PLAN-ONLY",
                    "description": "Meta may propose a detached MetaLiftPlan, but carrier extension is executed only by the lift subsystem and committed by the engine.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "META-NO-AUTH",
                    "description": "Meta judgments, rewrites, plans, and lift proposals cannot mint authority.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "META-SELECTION-ONLY",
                    "description": "Meta selects an OperatorKey from admitted operators based on declared MetaRules and existing evidence; it does not instantiate or execute operators.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "certify": "forbidden",
                "execute": "forbidden",
                "carrier_mutation": "forbidden",
                "lift_execution": "forbidden",
                "engine_loop": "forbidden",
                "runtime_orchestration": "forbidden",
                "search": "forbidden_except_declared_finite_structural_classification",
                "deterministic": True,
                "total_over_admitted_domain": True,
                "stateless": True,
                "read_only": True,
                "typed_failure_required": True,
                "detached_plan_output_required": True,
            },
            allowed=[
                "read admitted operator descriptors",
                "read immutable MeasurementRefs",
                "read immutable EvaluationResults",
                "read externally checked functional evidence",
                "read immutable traces and attempt history",
                "read declared carrier descriptions",
                "apply declared deterministic MetaRules over finite admitted operator set",
                "classify structural admissibility",
                "classify typed composability",
                "classify rewrite admissibility",
                "emit OperatorSelection",
                "emit CompositionPlan",
                "emit RewritePlan",
                "emit detached MetaLiftPlan",
                "emit NoLawfulContinuation",
                "emit typed refusal",
                "emit structural rejection reason",
                "emit TraceSignal",
                "attach non-authoritative provenance",
            ],
            forbidden=[
                "compute Φ₁",
                "compute Γ₂",
                "compute R_cl",
                "compute Ξ",
                "call Phi1Functional",
                "call Gamma2Functional",
                "call XiFunctional",
                "classify trichotomy",
                "mint CertifiedAuthority",
                "call CertifiedAuthority::certify",
                "call authority_from_outcome_f13",
                "call terminalize",
                "emit AuthorityEffect::Authorize",
                "execute operator",
                "execute engine",
                "apply lift",
                "mutate carrier",
                "mutate state",
                "accept candidate as runtime state",
                "rank by canonical functionals",
                "run adaptive search",
                "perform MCTS",
                "invoke Phi repeatedly over operators",
                "score candidates itself",
                "learn a reward model",
                "try operators until one works",
                "optimize over the operator space",
                "instantiate operator implementations",
                "perform IO",
                "return opaque string-only failure",
                "return None as failure",
            ],
            judgment_shape={
                "preferred": "Result<MetaResult, MetaFailure>",
                "allowed_meta_result_variants": [
                    "OperatorSelection",
                    "CompositionPlan",
                    "RewritePlan",
                    "MetaLiftPlan",
                    "NoLawfulContinuation",
                    "MetaFailure",
                ],
                "subordinate_structural_judgments": [
                    "Admissible",
                    "Inadmissible",
                    "Composable",
                    "NotComposable",
                    "RewriteAllowed",
                    "RewriteRejected",
                    "TypedRefusal",
                ],
                "notes": [
                    "OperatorSelection returns an OperatorKey, not an Operator instance.",
                    "Admissible does not mean executed.",
                    "Composable does not mean composed.",
                    "MetaLiftPlan does not mean lift executed.",
                    "RewriteAllowed does not mean authority.",
                    "Meta plans control flow; Pipeline enacts control flow.",
                ],
            },
            operator_selection={
                "detached": True,
                "authority_effect": "none",
                "required_fields": [
                    "selection_id",
                    "operator_key",
                    "operator_descriptor_ref",
                    "state_ref",
                    "evaluation_refs",
                    "measurement_refs",
                    "precondition_refs",
                    "selection_rule_id",
                    "selection_basis_refs",
                    "authority_effect_none",
                ],
            },
            meta_lift_plan={
                "detached": True,
                "semantic_execution_owner": "omega_lifts",
                "durable_commit_owner": "Engine",
                "required_fields": [
                    "source_ref",
                    "obstruction_ref",
                    "carrier_before_ref",
                    "proposed_carrier_after_descriptor",
                    "declared_lift_rule",
                    "rollback_requirements",
                    "validation_requirements",
                    "authority_effect_none",
                ],
                "must_not_include": [
                    "executed_state",
                    "CertifiedAuthority",
                    "terminal_status_authorized",
                ],
            },
            exhaustion_inputs={
                "stateless": True,
                "allowed_references": [
                    "OperatorAttemptRef",
                    "OperatorFixedPointRef",
                    "OperatorFailureRef",
                    "EvaluationRef",
                    "MeasurementRef",
                ],
                "notes": [
                    "History is provided via immutable external Trace/Replay or RunState.",
                    "Meta maintains no mutable hidden state.",
                ],
            },
            trace_signal_rule={
                "emits_trace_signal": True,
                "emits_trace_artifact": False,
                "allowed_signals": [
                    "META_SELECTED_OPERATOR",
                    "META_PROPOSED_LIFT",
                    "META_REFUSED_CONTINUATION",
                    "META_CLASSIFIED_COMPOSITION",
                ],
                "notes": [
                    "TraceSignal is sent to Trace Coordinator.",
                    "MetaResult is sent to Pipeline/RunCoordinator for execution decision.",
                    "TraceSignal must not drive execution.",
                ],
            },
            failure_shape={
                "enum": "MetaFailure",
                "required_variants": [
                    "OutsideAdmittedDomain",
                    "MalformedOperatorDescriptor",
                    "MalformedTrace",
                    "MalformedCandidate",
                    "CompositionTypeMismatch",
                    "CarrierChangeRequiresLiftPlan",
                    "LiftPlanPreconditionsMissing",
                    "RewriteRuleNotApplicable",
                    "NonFiniteInput",
                ],
            },
            composition_firewall={
                "closure_claim_status": "not_proven",
                "generativity_claim_status": "not_proven",
                "notes": [
                    "Meta may classify typed composition.",
                    "Meta does not prove operator closure.",
                    "Meta does not prove operators arise from obstruction management.",
                    "Meta does not execute generator tapes.",
                    "String-level composition is not executable composition.",
                ],
            },
            validator_requirements={
                "forbidden_substrings": [
                    "CertifiedAuthority",
                    "authority_from_outcome_f13",
                    "terminalize",
                    "mint_authority",
                    "Phi1Functional",
                    "Gamma2Functional",
                    "XiFunctional",
                    "classify_exact",
                    "ExactRepair",
                    "AuthorityEffect::Authorize",
                    "apply_lift",
                    "execute_lift",
                    "mutate_state",
                    "mutate_carrier",
                    "run_engine",
                    "while ",
                    "loop ",
                    "thread_rng",
                    "rand::",
                    "std::fs",
                    "File::",
                    "unwrap()",
                    "expect(",
                ],
                "required_patterns": ["Result<", "MetaFailure"],
                "required_tests": [
                    "meta_is_deterministic",
                    "meta_is_read_only",
                    "meta_outputs_judgment_or_plan",
                    "meta_does_not_execute_plan",
                    "meta_lift_is_detached_plan_only",
                    "meta_does_not_compute_functionals",
                    "meta_does_not_mint_authority",
                    "meta_rejects_type_mismatch",
                ],
            },
            lean_obligations=[
                {
                    "id": "META-L0",
                    "theorem": "Meta judgments are read-only classifications over admitted descriptors/traces/candidates.",
                    "status": "needed",
                },
                {
                    "id": "META-L1",
                    "theorem": "MetaLiftPlan is detached and does not mutate carrier.",
                    "status": "needed",
                },
                {
                    "id": "META-L2",
                    "theorem": "Meta composability judgment does not imply execution.",
                    "status": "needed",
                },
                {
                    "id": "META-L3",
                    "theorem": "Meta rewrite admissibility does not imply authority.",
                    "status": "needed",
                },
                {"id": "META-L4", "theorem": "Meta cannot mint authority.", "status": "needed"},
                {
                    "id": "META-L5",
                    "theorem": "Meta does not prove operator closure or generativity.",
                    "status": "needed",
                },
                {
                    "id": "META-L6",
                    "theorem": "Meta operator selection does not imply operator execution.",
                    "status": "needed",
                },
                {
                    "id": "META-L7",
                    "theorem": "Meta selection depends only on admitted immutable inputs and declared MetaRule.",
                    "status": "needed",
                },
                {
                    "id": "META-L8",
                    "theorem": "Meta cannot compute or alter functional measurements used in selection.",
                    "status": "needed",
                },
                {
                    "id": "META-L9",
                    "theorem": "Selected Operator must belong to the admitted operator ecology supplied to Meta.",
                    "status": "needed",
                },
                {
                    "id": "META-L10",
                    "theorem": "Meta cannot select an Operator whose declared preconditions are unsatisfied.",
                    "status": "needed",
                },
                {
                    "id": "META-L11",
                    "theorem": "If no same-regime Operator is lawfully selectable, Meta returns either MetaLiftPlan or NoLawfulContinuation; it may not synthesize a hidden Operator.",
                    "status": "needed",
                },
                {
                    "id": "META-L12",
                    "theorem": "MetaLiftPlan does not imply carrier extension.",
                    "status": "needed",
                },
                {
                    "id": "META-L13",
                    "theorem": "Repeated identical MetaInput under identical MetaRule produces identical MetaResult.",
                    "status": "needed",
                },
            ],
            notes=[
                "Meta is not an Engine.",
                "Meta is not a Generator.",
                "Meta is not a Certifier.",
                "Meta is not a Functional.",
                "Meta selects the next OperatorKey, but Pipeline enacts execution.",
                "Meta may propose lift plans, but it may not execute lifts.",
                "Lift computes; Engine commits.",
                "Carrier extension requires explicit lift/engine validation and rollback.",
            ],
            relationships={
                "extends": ["urn:omega:governance:base_contract:v1.0.0", "os:base_legacy_contract"]
            },
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:meta_planner",
            name="MetaPlanner Contract",
            title="MetaPlanner — General Higher-Order Planner",
            version="1.2.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="enforced",
            description="MetaPlanner is the stateless, deterministic higher-order control planner. It consumes EvaluationResults (J), MeasurementRefs (M), admitted operator descriptors (O), and immutable attempt/trace history (H). It selects the next lawful Operator (OperatorSelection), proposes a regime-lift request (MetaLiftRequest) when the current operator regime is exhausted, or returns typed no-continuation (NoLawfulContinuation). Formally, M: (J, O, H, S) -> OperatorSelection | MetaLiftRequest | NoLawfulContinuation. MetaPlanner does not decide whether a lift is proven/admissible (that is MetaLiftJudgment), does not issue licenses (that is LicensingBoundary), does not measure, execute, or mutate state.\n",
            layer="OS",
            module_path="meta",
            governs=["meta/**", "operator/meta/**", "omega_*/*meta*.rs"],
            does_not_govern=[
                "operator/lambda/**",
                "operator/reducer/**",
                "operator/transform/**",
                "generator/**",
                "constructor/**",
                "functional/**",
                "homological/**",
                "lift/**",
                "certifier/**",
                "replay/**",
                "id_run/**",
                "pipeline/**",
                "engines/**",
            ],
            claims=[
                {
                    "id": "OP-L0-META-PLANNER",
                    "description": "MetaPlanner is a deterministic, read-only higher-order planner over admitted operator descriptors, immutable measurements, evaluation judgments, traces, and carrier descriptions. It selects a lawful next Operator, emits a MetaLiftRequest when a regime is exhausted, or returns typed no-continuation. It does not execute, measure, evaluate evidence, judge lifts, or issue licenses.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "META-PLANNER-NO-EXECUTION",
                    "description": "MetaPlanner emits selections or lift requests; it does not execute operators, engines, repairs, or lifts.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "META-PLANNER-LIFT-REQUEST-ONLY",
                    "description": "MetaPlanner may emit a detached MetaLiftRequest (AuthorityEffect::EvidenceOnly), but carrier extension judgment is performed by MetaLiftJudgment and execution is committed by Engine.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "META-PLANNER-NO-AUTH",
                    "description": "MetaPlanner selections and lift requests carry AuthorityEffect::None or EvidenceOnly; MetaPlanner cannot mint authority or issue licenses.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "META-PLANNER-SELECTION-ONLY",
                    "description": "MetaPlanner selects an OperatorKey from admitted operators based on declared MetaRules and existing evidence; it does not instantiate or execute operators.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "certify": "forbidden",
                "execute": "forbidden",
                "carrier_mutation": "forbidden",
                "lift_execution": "forbidden",
                "engine_loop": "forbidden",
                "runtime_orchestration": "forbidden",
                "search": "forbidden_except_declared_finite_structural_classification",
                "deterministic": True,
                "total_over_admitted_domain": True,
                "stateless": True,
                "read_only": True,
                "typed_failure_required": True,
                "detached_plan_output_required": True,
            },
            allowed=[
                "read admitted operator descriptors",
                "read immutable MeasurementRefs",
                "read immutable EvaluationResults",
                "read externally checked functional evidence",
                "read immutable traces and attempt history",
                "read declared carrier descriptions",
                "apply declared deterministic MetaRules over finite admitted operator set",
                "classify structural admissibility",
                "classify typed composability",
                "classify rewrite admissibility",
                "emit OperatorSelection",
                "emit CompositionPlan",
                "emit RewritePlan",
                "emit detached MetaLiftRequest",
                "emit NoLawfulContinuation",
                "emit typed refusal",
                "emit structural rejection reason",
                "emit TraceSignal",
                "attach non-authoritative provenance",
            ],
            forbidden=[
                "compute Φ₁",
                "compute Γ₂",
                "compute R_cl",
                "compute Ξ",
                "call Phi1Functional",
                "call Gamma2Functional",
                "call XiFunctional",
                "classify trichotomy",
                "mint CertifiedAuthority",
                "mint LiftLicense",
                "judge MetaLiftAdmissibility",
                "call CertifiedAuthority::certify",
                "call terminalize",
                "emit AuthorityEffect::Authorize",
                "execute operator",
                "execute engine",
                "apply lift",
                "mutate carrier",
                "mutate state",
                "accept candidate as runtime state",
                "run adaptive search",
                "perform MCTS",
            ],
            judgment_shape={
                "preferred": "Result<MetaPlannerResult, MetaPlannerFailure>",
                "allowed_meta_result_variants": [
                    "OperatorSelection",
                    "CompositionPlan",
                    "RewritePlan",
                    "MetaLiftRequest",
                    "NoLawfulContinuation",
                    "MetaPlannerFailure",
                ],
                "subordinate_structural_judgments": [
                    "Admissible",
                    "Inadmissible",
                    "Composable",
                    "NotComposable",
                    "RewriteAllowed",
                    "RewriteRejected",
                    "TypedRefusal",
                ],
            },
            operator_selection={
                "detached": True,
                "authority_effect": "none",
                "required_fields": [
                    "selection_id",
                    "operator_key",
                    "operator_descriptor_ref",
                    "state_ref",
                    "evaluation_refs",
                    "measurement_refs",
                    "precondition_refs",
                    "selection_rule_id",
                    "selection_basis_refs",
                    "authority_effect_none",
                ],
            },
            meta_lift_request={
                "detached": True,
                "authority_effect": "evidence_only",
                "semantic_target": "LiftSubsystem",
                "required_fields": [
                    "request_id",
                    "source_ref",
                    "obstruction_ref",
                    "carrier_before_ref",
                    "regime_exhaustion_evidence_refs",
                    "authority_effect_evidence_only",
                ],
                "must_not_include": ["executed_state", "LiftLicense", "CertifiedAuthority"],
            },
            authority_ascent={
                "ladder": [
                    "MetaLiftRequest (AuthorityEffect::EvidenceOnly)",
                    "MetaLiftPlan (AuthorityEffect::EvidenceOnly)",
                    "DetachedLiftResult (AuthorityEffect::None or EvidenceOnly)",
                    "Certificate evidence (EvidenceOnly)",
                    "MetaLiftJudgment (AuthorityEffect::RequestsDecision)",
                    "LiftLicense (AuthorityEffect::AuthorizesTransition — created ONLY by LicensingBoundary)",
                    "EngineAction (AuthorityEffect::StateTransition — committed ONLY by Engine)",
                ]
            },
            canonical_workflow={
                "sequence": [
                    "MetaPlanner produces MetaLiftRequest when regime is exhausted.",
                    "Lift subsystem constructs detached proposed carrier extension (MetaLiftPlan / ProposedCarrier).",
                    "Functionals produce MeasurementEvidence; Certifiers produce checked certificate evidence.",
                    "MetaLiftJudgment evaluates submitted evidence references and emits MetaLiftJudgment (RequestsDecision).",
                    "LicensingBoundary evaluates judgment and issues LiftLicense (AuthorizesTransition).",
                    "Engine commits the exact already-computed licensed ProposedCarrier to runtime state.",
                ]
            },
            exhaustion_inputs={
                "stateless": True,
                "allowed_references": [
                    "OperatorAttemptRef",
                    "OperatorFixedPointRef",
                    "OperatorFailureRef",
                    "EvaluationRef",
                    "MeasurementRef",
                ],
                "notes": [
                    "History is provided via immutable external Trace/Replay or RunState.",
                    "Meta maintains no mutable hidden state.",
                ],
            },
            trace_signal_rule={
                "produces_trace_signal": True,
                "emits_trace_artifact": False,
                "allowed_signals": [
                    "META_SELECTED_OPERATOR",
                    "META_PROPOSED_LIFT",
                    "META_REFUSED_CONTINUATION",
                    "META_CLASSIFIED_COMPOSITION",
                ],
                "notes": [
                    "TraceSignal is returned to caller and handed to the Runtime Trace Coordinator.",
                    "MetaResult is sent to Pipeline/RunCoordinator for execution decision.",
                    "TraceSignal must not drive execution.",
                ],
            },
            failure_shape={
                "enum": "MetaFailure",
                "required_variants": [
                    "OutsideAdmittedDomain",
                    "MalformedOperatorDescriptor",
                    "MalformedTrace",
                    "MalformedCandidate",
                    "CompositionTypeMismatch",
                    "CarrierChangeRequiresLiftPlan",
                    "LiftPlanPreconditionsMissing",
                    "RewriteRuleNotApplicable",
                    "NonFiniteInput",
                ],
            },
            composition_firewall={
                "closure_claim_status": "not_proven",
                "generativity_claim_status": "not_proven",
                "notes": [
                    "Meta may classify typed composition.",
                    "Meta does not prove operator closure.",
                    "Meta does not prove operators arise from obstruction management.",
                    "Meta does not execute generator tapes.",
                    "String-level composition is not executable composition.",
                ],
            },
            validator_requirements={
                "forbidden_substrings": [
                    "CertifiedAuthority",
                    "authority_from_outcome_f13",
                    "terminalize",
                    "mint_authority",
                    "Phi1Functional",
                    "Gamma2Functional",
                    "XiFunctional",
                    "classify_exact",
                    "ExactRepair",
                    "AuthorityEffect::Authorize",
                    "apply_lift",
                    "execute_lift",
                    "mutate_state",
                    "mutate_carrier",
                    "run_engine",
                    "while ",
                    "loop ",
                    "thread_rng",
                    "rand::",
                    "std::fs",
                    "File::",
                    "unwrap()",
                    "expect(",
                ],
                "required_patterns": ["Result<", "MetaFailure"],
                "required_tests": [
                    "meta_is_deterministic",
                    "meta_is_read_only",
                    "meta_outputs_judgment_or_plan",
                    "meta_does_not_execute_plan",
                    "meta_lift_is_detached_plan_only",
                    "meta_does_not_compute_functionals",
                    "meta_does_not_mint_authority",
                    "meta_rejects_type_mismatch",
                ],
            },
            lean_obligations=[
                {
                    "id": "META-L0",
                    "theorem": "Meta judgments are read-only classifications over admitted descriptors/traces/candidates.",
                    "status": "needed",
                },
                {
                    "id": "META-L1",
                    "theorem": "MetaLiftPlan is detached and does not mutate carrier.",
                    "status": "needed",
                },
                {
                    "id": "META-L2",
                    "theorem": "Meta composability judgment does not imply execution.",
                    "status": "needed",
                },
                {
                    "id": "META-L3",
                    "theorem": "Meta rewrite admissibility does not imply authority.",
                    "status": "needed",
                },
                {"id": "META-L4", "theorem": "Meta cannot mint authority.", "status": "needed"},
                {
                    "id": "META-L5",
                    "theorem": "Meta does not prove operator closure or generativity.",
                    "status": "needed",
                },
                {
                    "id": "META-L6",
                    "theorem": "Meta operator selection does not imply operator execution.",
                    "status": "needed",
                },
                {
                    "id": "META-L7",
                    "theorem": "Meta selection depends only on admitted immutable inputs and declared MetaRule.",
                    "status": "needed",
                },
                {
                    "id": "META-L8",
                    "theorem": "Meta cannot compute or alter functional measurements used in selection.",
                    "status": "needed",
                },
                {
                    "id": "META-L9",
                    "theorem": "Selected Operator must belong to the admitted operator ecology supplied to Meta.",
                    "status": "needed",
                },
                {
                    "id": "META-L10",
                    "theorem": "Meta cannot select an Operator whose declared preconditions are unsatisfied.",
                    "status": "needed",
                },
                {
                    "id": "META-L11",
                    "theorem": "If no same-regime Operator is lawfully selectable, Meta returns either MetaLiftPlan or NoLawfulContinuation; it may not synthesize a hidden Operator.",
                    "status": "needed",
                },
                {
                    "id": "META-L12",
                    "theorem": "MetaLiftPlan does not imply carrier extension.",
                    "status": "needed",
                },
                {
                    "id": "META-L13",
                    "theorem": "Repeated identical MetaInput under identical MetaRule produces identical MetaResult.",
                    "status": "needed",
                },
            ],
            notes=[
                "Meta is not an Engine.",
                "Meta is not a Generator.",
                "Meta is not a Certifier.",
                "Meta is not a Functional.",
                "Meta selects the next OperatorKey, but Pipeline enacts execution.",
                "Meta may propose lift plans, but it may not execute lifts.",
                "Lift computes; Engine commits.",
                "Carrier extension requires explicit lift/engine validation and rollback.",
            ],
            relationships={
                "extends": ["urn:omega:governance:base_contract:v1.0.0", "os:base_legacy_contract"]
            },
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:omega_id_run",
            name="Omega ID Run Runner",
            version="1.0.0",
            kind="runtime_module_contract",
            status="quarantined",
            enforcement_status="partially_enforced",
            description="omega_id_run::run is a CODA-FOC diagnostic/deposit runner. It wires seed construction, finite cochain realization, canonical functional calls, lift-attempt delegation, checked-packet construction, verifier artifact emission, and deposit output for a single obstruction-discovery run. It does not own canonical mathematics, does not own lift policy, does not mint authority, does not certify authority, and does not prove operad generation.\n",
            layer="OS",
            crate="omega_id_run",
            module_path="omega_id_run::run",
            role="diagnostic_deposit_runner",
            governs=["omega_engine/crates/omega_id_run/src/run.rs"],
            does_not_govern=[
                "omega_functional/**",
                "omega_homological/**",
                "omega_lifts/**",
                "omega_certifiers/**",
                "omega_replay/**",
                "omega_pipeline/**",
                "omega_engines/**",
                "operators/**",
                "meta/**",
            ],
            claims=[
                {
                    "id": "OS-RUN-NO-AUTH",
                    "description": "The runner never mints authority directly. It emits CheckedPacket/deposit artifacts for omega_replay verification and omega_certifiers terminalization.",
                    "status": "active",
                    "provenance": "Theorem II.7 / authority firewall doctrine; verify exact source citation",
                },
                {
                    "id": "OS-RUN-DIAGNOSTIC",
                    "description": "The runner is a diagnostic/deposit orchestration layer, not a canonical functional kernel.",
                    "status": "active",
                    "provenance": "Omega Engine crate boundary doctrine",
                },
                {
                    "id": "OS-RUN-DELEGATES-FUNCTIONALS",
                    "description": "Φ₁, Γ₂, R_cl, Ξ, and trichotomy are computed only by canonical functional crates.",
                    "status": "active",
                    "provenance": "omega_functional boundary",
                },
                {
                    "id": "OS-RUN-DELEGATES-LIFTS",
                    "description": "Lift candidates, lift verdicts, rollback, and carrier-growth policy are delegated to omega_lifts or the explicit lift boundary.",
                    "status": "active",
                    "provenance": "omega_lifts boundary",
                },
                {
                    "id": "OS-RUN-EMITS-CHECKED-PACKET",
                    "description": "The runner may emit CheckedPacket/deposit artifacts for independent replay and certifier verification.",
                    "status": "active",
                    "provenance": "omega_certifiers / omega_replay boundary",
                },
                {
                    "id": "OS-RUN-NO-OPERAD-CLAIM",
                    "description": "The runner may record generator/operator traces, but does not prove executable operad closure or generator emergence.",
                    "status": "active",
                    "provenance": "Operator OS quarantine doctrine",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "allowed_only_for_local_run_state_and_deposit_assembly",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "certify_authority": "forbidden",
                "lift_policy_ownership": "forbidden",
                "operad_claims": "forbidden",
                "evaluator_policy_ownership": "forbidden",
                "exactness_required_for_certified_outputs": True,
                "checked_packet_output_allowed": True,
                "deposit_output_allowed": True,
                "replay_output_allowed": False,
            },
            allowed=[
                "construct seed-specific run context",
                "call omega_homological for finite cochain realization and cohomology reports",
                "call omega_functional for verified Φ₁, Γ₂, R_cl, Ξ, and trichotomy",
                "call omega_lifts for lift attempt records and rollback requirements",
                "call omega_certifiers to construct CheckedPacket or closure/counterfeit artifacts",
                "emit deposit files",
                "emit verifier scripts or verifier inputs",
                "emit SHA manifests",
                "emit non-authoritative diagnostic traces",
                "emit generator/operator shadow tape marked non-executable unless executable operator law exists",
            ],
            forbidden=[
                "compute Φ₁ locally",
                "compute Γ₂ locally",
                "compute R_cl locally",
                "compute Ξ locally",
                "classify trichotomy locally",
                "mint CertifiedAuthority",
                "call CertifiedAuthority::certify",
                "call authority_from_outcome_f13",
                "call terminalize",
                "emit AuthorityEffect::Authorize",
                "treat raw_residual_l1 as Φ₁",
                "treat raw L¹/L² diagnostic mass as quotient obstruction mass",
                "execute lift policy locally",
                "accept lift candidates locally",
                "rank candidates by authority",
                "claim ExactRepair from string status",
                "claim operad composition from string tape",
                "claim QM derivation",
                "claim Born derivation",
                "hide f64 approximations inside certified exact outputs",
                "swallow verifier failure",
                "continue after failed d₁d₀ = 0 check",
            ],
            delegation={
                "cochain_complex": {
                    "owner": "omega_homological",
                    "runner_may_call": True,
                    "runner_must_not_reimplement": True,
                },
                "functionals": {
                    "owner": "omega_functional",
                    "required_calls": [
                        "Phi1Functional or verified Φ₁ certificate replay",
                        "Gamma2Functional",
                        "R_cl computation from verified Φ₁ and Γ₂",
                        "XiFunctional only as tertiary diagnostic",
                        "CertifiedExactTrichotomy",
                    ],
                    "runner_must_not_reimplement": True,
                },
                "lifts": {
                    "owner": "omega_lifts",
                    "runner_may_record_attempts": True,
                    "runner_must_not_own_policy": True,
                    "runner_must_not_execute_hidden_lift": True,
                },
                "certifiers": {
                    "owner": "omega_certifiers",
                    "runner_may_emit_checked_packet": True,
                    "runner_must_not_terminalize": True,
                    "runner_must_not_mint_authority": True,
                },
                "replay": {
                    "owner": "omega_replay",
                    "replay_role": "independent_verifier",
                    "replay_mints_authority": False,
                    "notes": [
                        "Replay verifies deposits and packets.",
                        "Replay may return verification verdicts.",
                        "Replay must not be the authority minter.",
                    ],
                },
            },
            outputs={
                "allowed": [
                    "RunResult",
                    "DiagnosticVector",
                    "CheckedPacket",
                    "ClosureCertificate",
                    "CounterfeitReport",
                    "DepositManifest",
                    "VerifierInput",
                    "VerifierScript",
                    "sha256sums",
                    "NonAuthoritativeTrace",
                ],
                "forbidden": [
                    "CertifiedAuthority",
                    "AuthorityEffect::Authorize",
                    "TerminalAuthority",
                    "ExecutedLift",
                    "AcceptedCandidate",
                ],
            },
            exactness={
                "certified_outputs_must_be_exact": True,
                "f64_allowed_only_for": "diagnostic_display_or_non_authoritative_qm_diagnostics",
                "raw_mass_fields_must_use_prefix": "raw_",
                "forbidden_field_names_for_raw_mass": ["phi1", "obstruction_mass", "quotient_mass"],
                "required_checks": [
                    "finite dimensions",
                    "matrix dimensions",
                    "d₁d₀ = 0 exactly",
                    "verified Φ₁ certificate or exact replay",
                    "verified Γ₂ from canonical functional",
                    "trichotomy consistency",
                    "closure certificate consistency",
                    "SHA manifest integrity",
                ],
            },
            validator_requirements={
                "forbidden_substrings": [
                    "CertifiedAuthority::certify",
                    "authority_from_outcome_f13",
                    "mint_authority",
                    "terminalize(",
                    "exact_status: &str",
                    "seed_name: &str",
                    "classify_residual(",
                    "gamma2_l1",
                    "let phi1 = h1.iter().map",
                    "AuthorityEffect::Authorize",
                    "FullCertifier",
                    "fn guarded_strictly_improves",
                    "fn eval_adjoin_repair",
                    "fn eval_face_fill",
                    "fn eval_edge_split",
                    "fn eval_cycle_hub",
                    "fn lift_gate",
                    "PHOTON",
                    "FERMION",
                    "Higgs",
                    "operad",
                ],
                "required_substrings": ["CheckedPacket", "Gamma2Functional", "Phi1Functional"],
                "required_tests": [
                    "runner_does_not_mint_authority",
                    "runner_delegates_phi1_to_functional",
                    "runner_delegates_gamma2_to_functional",
                    "runner_rejects_failed_d1d0",
                    "runner_outputs_checked_packet",
                    "runner_delegates_lift_policy",
                    "runner_emits_non_authoritative_deposit",
                    "runner_does_not_claim_operad_closure",
                    "runner_does_not_treat_raw_l1_as_phi1",
                ],
            },
            lean_obligations=[
                {
                    "id": "RUN-L0",
                    "theorem": "Runner orchestration does not change canonical functional semantics.",
                    "status": "needed",
                },
                {
                    "id": "RUN-L1",
                    "theorem": "If runner emits CheckedPacket, packet authority still requires certifier terminalization.",
                    "status": "needed",
                },
                {"id": "RUN-L2", "theorem": "Runner cannot mint authority.", "status": "needed"},
                {
                    "id": "RUN-L3",
                    "theorem": "Runner trace/deposit replay preserves Φ₁, Γ₂, R_cl, Ξ, and trichotomy consistency.",
                    "status": "needed",
                },
                {
                    "id": "RUN-L4",
                    "theorem": "Generator/operator tape emitted by runner is not executable composition without typed apply and composition law.",
                    "status": "needed",
                },
                {
                    "id": "RUN-L5",
                    "theorem": "Failed d₁d₀ = 0 check prevents certified deposit emission.",
                    "status": "needed",
                },
            ],
            notes=[
                "Do not call omega_id_run an Engine under engine.contract.yaml.",
                "Do not call omega_id_run an operad layer.",
                "omega_id_run is a runner/deposit orchestrator over canonical crates.",
                "omega_replay verifies; omega_certifiers terminalizes under the sealed authority boundary.",
                "CheckedPacket emission is not authority minting.",
                "Deposit emission is not authority minting.",
            ],
            relationships={
                "extends": ["urn:omega:governance:base_contract:v1.0.0", "os:base_legacy_contract"],
                "coalescence_mode": "compatibility_alias",
                "coalesces_with": ["urn:omega:rust:omega_id_run:omega_id_run:v1.1.0"],
            },
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:operator",
            name="Root Operator Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="partial",
            enforcement_scope="General operator doctrine. The finite Genesis report profile checks a detached partition-copy operation and its external rank witness; no claim is made that every legacy Operator obeys these rules.",
            description="An Operator is a deterministic, stateless, single-step typed transformation over admitted BaseTypes. Every admitted Operator is Phi-nonincreasing over its admitted domain (Phi(output) <= Phi(input)), established externally by a witness or declared theorem. An Operator maps input to output through one structural transformation without search, iteration over alternatives, runtime orchestration, hidden carrier lift, authority minting, or canonical functional computation.\n",
            layer="OS",
            module_path="operators::operator_identity",
            governs=[
                "operators/**",
                "operators/lambdas/**",
                "operators/reducers/**",
                "operators/transforms/**",
            ],
            does_not_govern=[
                "omega_functional/**",
                "omega_homological/**",
                "omega_lifts/**",
                "omega_certifiers/**",
                "omega_replay/**",
                "omega_id_run/**",
                "omega_pipeline/**",
                "omega_engines/**",
                "meta/**",
            ],
            claims=[
                {
                    "id": "OP-L0",
                    "description": "Operator purity model: deterministic stateless map with typed failure.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L0",
                },
                {
                    "id": "OP-L2",
                    "description": "Every admitted Operator is Phi-nonincreasing over its admitted domain: externally established Phi(output) <= Phi(input).\n",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L2",
                },
                {
                    "id": "OP-L6",
                    "description": "Typed operator composition requires exact domain/codomain match or an explicit Adapter/MetaLift.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L6",
                },
                {
                    "id": "OP-L7",
                    "description": "Operators are single-step; repetition and sequencing belong to Pipeline/Runner orchestration. Each durable step is committed through Engine.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L7",
                },
                {
                    "id": "OP-L8",
                    "description": "Authority firewall: operator composition cannot mint authority.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L8",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "hidden_lift": "forbidden",
                "search": "forbidden",
                "runtime_orchestration": "forbidden",
                "side_effects": "forbidden",
                "operator_calls_operator": "forbidden",
                "phi_nonincrease_required": True,
                "typed_failure_required": True,
                "deterministic": True,
                "stateless": True,
                "single_step": True,
            },
            phi_law={
                "operator_may_compute_phi": False,
                "phi_nonincrease_required": True,
                "relation": "Phi(output) <= Phi(input)",
                "witness_source": "canonical_functional_or_replay_layer",
                "admission_requires": [
                    "declared theorem/certificate covering admitted domain",
                    "or external application witness",
                ],
            },
            allowed=[
                "read immutable input",
                "perform one deterministic structural transformation",
                "return typed output",
                "return typed failure",
                "expose declared metadata",
                "declare local non-authoritative estimates",
            ],
            forbidden=[
                "compute Φ₁",
                "compute Γ₂",
                "compute R_cl",
                "compute Ξ",
                "mint CertifiedAuthority",
                "call terminalize",
                "call authority_from_outcome_f13",
                "call CertifiedAuthority::certify",
                "perform search over candidates",
                "rank alternatives",
                "iterate until convergence",
                "orchestrate multiple operators",
                "mutate global state",
                "perform IO",
                "silently enlarge carrier",
                "reinterpret carrier to make an operation executable",
                "return opaque string-only failure",
                "return None as failure",
            ],
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:process_lifecycle:v2.0.0",
            title="Process Lifecycle & State Machine",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Process lifecycle manager enforcing valid transitions (INIT -> RUN -> HALT -> COMPOST).",
                "invariants": [
                    "Invalid state transitions are rejected with Refusal.",
                    "Halted processes clean up all allocated child resources.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {
                    "carrier_type": "ProcessLifecycleCarrier",
                    "operations": [],
                },
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:projector",
            name="Projector Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="enforced",
            description="A Projector is a deterministic, stateless, single-step typed Operator that maps a Carrier space onto a well-defined residual subspace or quotient space. It satisfies idempotency (P(P(x)) = P(x)) under a specific TiePolicy and is Phi-nonincreasing.\n",
            layer="OS",
            module_path="operators::projector",
            governs=["operators/projectors/**"],
            does_not_govern=["omega_functional/**", "omega_certifiers/**"],
            claims=[
                {
                    "id": "PROJ-L1",
                    "description": "Projectors map from a carrier space onto a valid subspace with deterministic loss of information.",
                    "status": "active",
                    "provenance": "Projector OS Doctrine PROJ-L1",
                },
                {
                    "id": "PROJ-L2",
                    "description": "Projectors are idempotent: repeated application yields the identical residual representative.",
                    "status": "active",
                    "provenance": "Projector OS Doctrine PROJ-L2",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "phi_nonincrease_required": True,
                "deterministic": True,
                "stateless": True,
                "idempotent": True,
            },
            relationships={
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_file_contract:file:v1.0.0",
                ]
            },
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:reducer",
            name="Reducer Operator Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="enforced",
            description="A Reducer is a deterministic, stateless, unary, same-carrier structural canonicalization operator over admitted Obstruction/BaseType state. It maps S -> S, removes declared redundancy or normalizes representation, is idempotent, does not increase its declared reduction measure κ (κ(R(s)) <= κ(s)), and satisfies the inherited root Operator law Phi(R(s)) <= Phi(s). A Reducer does not compute canonical functionals, search, loop to convergence, enlarge carrier, repair by hidden lift, terminalize, certify, authorize, or mutate runtime state.\n",
            layer="OS",
            module_path="operators::reducer",
            governs=["operators/reducers/**", "operators/reducer/**"],
            does_not_govern=[
                "constructors/**",
                "generators/**",
                "operators/lambdas/**",
                "operators/transforms/**",
                "omega_functional/**",
                "omega_homological/**",
                "omega_lifts/**",
                "omega_certifiers/**",
                "omega_replay/**",
                "omega_id_run/**",
                "omega_pipeline/**",
                "omega_engines/**",
                "meta/**",
            ],
            claims=[
                {
                    "id": "OP-L3",
                    "description": "Reducer idempotence theorem: R(R(s)) = R(s) over the admitted domain.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L3",
                },
                {
                    "id": "OP-L4",
                    "description": "Reducer non-expansion theorem: κ(R(s)) <= κ(s) for the declared reduction measure κ.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L4",
                },
                {
                    "id": "OP-L2-REDUCER",
                    "description": "Reducer inherited Phi non-increase theorem: Phi(R(s)) <= Phi(s) over the admitted domain.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L2",
                },
                {
                    "id": "OP-L7",
                    "description": "Operators are single-step; repeated execution belongs to Pipeline/Runner trace.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L7",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "certify": "forbidden",
                "carrier_enlargement": "forbidden",
                "hidden_lift": "forbidden",
                "search": "forbidden",
                "rank": "forbidden",
                "runtime_orchestration": "forbidden",
                "side_effects": "forbidden",
                "phi_nonincrease_required": True,
                "kappa_nonincrease_required": True,
                "idempotent": True,
                "deterministic": True,
                "stateless": True,
            },
            phi_law={
                "operator_may_compute_phi": False,
                "phi_nonincrease_required": True,
                "relation": "Phi(R(s)) <= Phi(s)",
                "kappa_relation": "kappa(R(s)) <= kappa(s)",
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0", "os:operator"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:rest_api:v2.0.0",
            title="REST API Gateway Gateway Specification",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "REST API gateway contract specifying standard HTTP semantics, status codes, and error payloads.",
                "invariants": [
                    "Endpoints return standard JSON Problem Details on error.",
                    "All modifying actions require idempotent command headers.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "RestApiCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:rest_verb_delete:v2.0.0",
            title="REST HTTP DELETE Elimination Protocol",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "HTTP DELETE protocol specification for resource elimination and tombstoning.",
                "invariants": [
                    "DELETE requests remove or tombstone the target resource.",
                    "Subsequent GET requests return 404 Not Found.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "RestVerbDeleteCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:rest_verb_get:v2.0.0",
            title="REST HTTP GET Query Protocol",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "HTTP GET protocol specification for safe, idempotent, side-effect-free resource queries.",
                "invariants": [
                    "GET requests are strictly side-effect-free.",
                    "Responses may be cached via ETag content digests.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "RestVerbGetCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:rest_verb_patch:v2.0.0",
            title="REST HTTP PATCH Partial Modification Protocol",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "HTTP PATCH protocol specification for atomic partial resource modifications.",
                "invariants": [
                    "PATCH operations apply JSON Patch or merge-patch atomically.",
                    "Partial patch failures roll back without modifying state.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "RestVerbPatchCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:rest_verb_post:v2.0.0",
            title="REST HTTP POST Command Protocol",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "HTTP POST protocol specification for state-mutating commands returning Result receipts.",
                "invariants": [
                    "POST requests execute mutating commands.",
                    "Successful execution returns 201 Created or 200 OK with receipt.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "RestVerbPostCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:rest_verb_put:v2.0.0",
            title="REST HTTP PUT Replacement Protocol",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "HTTP PUT protocol specification for idempotent full resource replacement.",
                "invariants": [
                    "PUT requests completely replace the target resource.",
                    "Repeated identical PUT requests produce identical state.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "RestVerbPutCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:retractor",
            name="Retractor Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="enforced",
            description="A Retractor is a deterministic, stateless, single-step typed Operator that safely reverses or unwinds a previous proposal or transformation within the same carrier space. It restores the prior structure state without destructive mutation, enforcing identical endpoints (before/after matching).\n",
            layer="OS",
            module_path="operators::retractor",
            governs=["operators/retractors/**"],
            does_not_govern=["omega_functional/**", "omega_certifiers/**"],
            claims=[
                {
                    "id": "RET-L1",
                    "description": "Retractors safely reverse proposals within the same carrier without escalating authority.",
                    "status": "active",
                    "provenance": "Retractor OS Doctrine RET-L1",
                }
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "phi_nonincrease_required": True,
                "deterministic": True,
                "stateless": True,
                "same_carrier_required": True,
            },
            relationships={
                "extends": [
                    "urn:omega:governance:base_contract:v1.0.0",
                    "urn:omega:constitution:base_file_contract:file:v1.0.0",
                ]
            },
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:sandbox_security:v2.0.0",
            title="Process Containment & Security Sandbox",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Process containment sandbox isolating subprocess execution, filesystem access, and network I/O.",
                "invariants": [
                    "Subprocesses execute in restricted sandbox namespaces.",
                    "Unauthorized filesystem or network calls are blocked.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "SandboxSecurityCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:os:task_scheduler:v2.0.0",
            title="Deterministic 8-Stage Waist Task Scheduler",
            kind="os_contract",
            layer="20_os_kernel",
            role="OperatingSystemKernel",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Deterministic task scheduler orchestrating 8-stage waist execution with step-level budget limits.",
                "invariants": [
                    "Execution order is deterministic and reproducible.",
                    "Tasks exceeding budget limit are halted with Refusal.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "TaskSchedulerCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="1.0.0",
            contract_id="os:transform",
            name="Transform Operator Contract",
            version="1.0.0",
            kind="os_doctrine_contract",
            status="active_doctrine",
            enforcement_status="enforced",
            description="A TransformOp is a deterministic, stateless, unary, same-carrier structural mapping over admitted BaseType/Obstruction state. It maps S -> S by rearranging, relabeling, transporting, reindexing, or representation-shifting structure while preserving declared invariants. As an admitted Operator under os:operator, every Transform satisfies the inherited Phi non-increase law: Phi(T(s)) <= Phi(s) (or Phi(T(s)) = Phi(s) for structure-preserving relabelings). A Transform does not compute canonical functionals, search, rank, lift, repair, terminalize, certify, authorize, orchestrate, or mutate runtime state.\n",
            layer="OS",
            module_path="operators::transform",
            governs=["operators/transforms/**", "operators/transform/**"],
            does_not_govern=[
                "constructors/**",
                "generators/**",
                "operators/lambdas/**",
                "operators/reducers/**",
                "omega_functional/**",
                "omega_homological/**",
                "omega_lifts/**",
                "omega_certifiers/**",
                "omega_replay/**",
                "omega_id_run/**",
                "omega_pipeline/**",
                "omega_engines/**",
                "meta/**",
            ],
            claims=[
                {
                    "id": "OP-L0-TRANSFORM",
                    "description": "Transform is structure-preserving and Phi-nonincreasing over its admitted domain.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "OP-L2-TRANSFORM",
                    "description": "Transform inherited Phi non-increase theorem: externally established Phi(T(s)) <= Phi(s).",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L2",
                },
                {
                    "id": "TRANSFORM-SAME-CARRIER",
                    "description": "Transform preserves carrier family, carrier rank, carrier universe, and admissible execution geometry.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine",
                },
                {
                    "id": "OP-L7",
                    "description": "Operators are single-step; repeated execution belongs to Pipeline/Runner trace.",
                    "status": "active",
                    "provenance": "Operator OS Doctrine OP-L7",
                },
            ],
            rules={
                "authority_effect": "none",
                "mutation": "forbidden",
                "canonical_functional_computation": "forbidden",
                "terminalize": "forbidden",
                "certify": "forbidden",
                "carrier_enlargement": "forbidden",
                "hidden_lift": "forbidden",
                "search": "forbidden",
                "rank": "forbidden",
                "runtime_orchestration": "forbidden",
                "side_effects": "forbidden",
                "phi_nonincrease_required": True,
                "deterministic": True,
                "stateless": True,
                "unary": True,
                "endomorphic": True,
                "same_carrier_required": True,
            },
            phi_law={
                "operator_may_compute_phi": False,
                "phi_nonincrease_required": True,
                "relation": "Phi(T(s)) <= Phi(s)",
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0", "os:operator"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:packet:providers:model_registry_v1:v1.0.0",
            title="Model Registry v1",
            kind="packet_contract",
            layer="50_os",
            role="PacketSpecification",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "LocalReplay",
                "runtime_enforcement": True,
                "clean_architecture_layer": "domain",
                "refusals": {
                    "may_emit": [
                        "MODEL_NOT_REGISTERED",
                        "MODEL_SIZE_UNDISCLOSED",
                        "MODEL_OVER_PARAMETER_CEILING",
                        "MODEL_NOT_OPEN_WEIGHTS",
                        "PARAM_UNSUPPORTED_BY_PROVIDER",
                    ]
                },
            },
            doctrine={
                "summary": "ModelRegistryV1 provides a fail-closed lookup of model deployments, published parameter counts, and open-weights certification.",
                "invariants": [
                    "Model parameter ceilings are enforced from an explicit registry table, never inferred from model IDs.",
                    "Mixture-of-experts models count nominal total parameters, not active parameters.",
                    "Models with undisclosed size or closed weights are refused under open-weight ceiling policies.",
                    "Models exceeding 70B total parameters are strictly refused for open-weight challenge tracks.",
                ],
                "non_roles": ["truth_oracle", "unbounded_proposer"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                ],
            },
            structure={
                "python_module": "omega_engine_providers.domain.model_registry",
                "python_type": "ModelRegistry",
                "form": "class",
                "fields": [
                    {"name": "provider", "type": "Provider"},
                    {"name": "model_id", "type": "str"},
                    {"name": "total_parameters", "type": "int | None"},
                    {"name": "open_weights", "type": "bool"},
                    {"name": "architecture", "type": "str"},
                    {"name": "source", "type": "str"},
                ],
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:system:facade:v2.0.0",
            title="System Execution Facade",
            kind="system_contract",
            layer="50_system",
            role="SystemFacade",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Public system execution facade validating external requests and delegating to application use cases.",
                "invariants": [
                    "Facade validates request schemas at boundary.",
                    "Facade returns Result[Receipt, Refusal] to callers.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "FacadeCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:system:run_persistence:v2.0.0",
            title="Versioned Run Folder Persistence",
            kind="system_contract",
            layer="50_system",
            role="SystemFacade",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Persists schema-bound run folders. Current Woland bundles contain receipt.json, uns.md, ddc.jsonl, summary.json, and uts.jsonl. Versioned readers retain historical novella.md bundles, including layouts with a byte-identical dda_actions.jsonl copy. Explicit historical writers retain their original versioned contracts.",
                "invariants": [
                    "Run folder inventory is versioned; the current Woland writer seals five physical files and no longer writes the dda_actions.jsonl copy.",
                    "Run directory is isolated under _ic/<agency>/<swarm>/runs/<task_key>/.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {"carrier_type": "RunPersistenceCarrier", "operations": []},
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
        Contract(
            schema_version="omega.contract.v2",
            contract_id="urn:omega:system:runtime_composition:v2.0.0",
            title="System Runtime Composition Root",
            kind="system_contract",
            layer="50_system",
            role="SystemFacade",
            status="active",
            council_owner="L3_logos_techne",
            descriptor={
                "authority_effect": "None",
                "evidence_ceiling": "ShapeOnly",
                "runtime_enforcement": False,
                "clean_architecture_layer": "domain",
                "dependencies": {"contracts": [], "lean4_theorems": []},
                "terminals": {"may_emit": [], "may_support": []},
                "refusals": {
                    "may_emit": [
                        "REFUSAL_INVALID_ARGUMENTS",
                        "REFUSAL_GATE_FAILED",
                        "REFUSAL_INVARIANT_BREACH",
                    ]
                },
            },
            doctrine={
                "summary": "Wires domain ports to concrete infrastructure adapters and configures execution runtime.",
                "invariants": [
                    "Composition root is the only layer allowed to instantiate concrete infrastructure adapters.",
                    "Domain core remains completely agnostic of wired adapters.",
                ],
                "non_roles": ["authority_source", "promotion_granter", "implicit_coercion"],
                "required_negative_capabilities": [
                    "no_self_certification",
                    "no_implicit_authority_upgrade",
                    "no_undeclared_state_transition",
                ],
            },
            specification={
                "algebraic_structure": {
                    "carrier_type": "RuntimeCompositionCarrier",
                    "operations": [],
                },
                "ports": {
                    "input_packet": "urn:omega:packet:work_packet:v1.0.0",
                    "output_packet": "urn:omega:packet:swarm_run_receipt:v1.0.0",
                    "error_type": "Refusal",
                },
                "verification": {"fitness_test": None, "lean4_file": None},
            },
            relationships={"extends": ["urn:omega:governance:base_contract:v1.0.0"]},
        ),
    ]
)
