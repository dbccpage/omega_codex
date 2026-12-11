"""Domain Layer for the Symbol Game Bounded Context.

Enforces pure business rules, value objects, aggregates, entities, and ports.
Zero dependencies on infrastructure or external frameworks.
"""

# ruff: noqa: I001
from __future__ import annotations

import importlib

# Foundational domain exceptions must be imported before errors to register compatibility aliases
from .exceptions import (  # noqa: I001
    BudgetExhaustedError,
    CanonicalizationError,
    ConfigurationError,
    ContractViolationError,
    DigestFormatError,
    DomainError,
    DomainRuleViolationError,
    DualWitnessRequiredError,
    EntityNotFoundError,
    ExecutionTimeoutError,
    ForbiddenAuthorityError,
    IllegalPathAccessError,
    InvalidStateError,
    InvariantViolationError,
    PacketSchemaError,
    PayloadSizeLimitExceededError,
    RefusalError,
    ResourceExhaustionError,
    SecurityPathViolationError,
    SymbolGameDomainError,
    SymbolGameError,
    SymbolGameValidationError,
)
from .errors import (
    FORBIDDEN_WIRE_KEYS,
    REFUSAL_ARRAY_NOT_SORTED,
    REFUSAL_AUTHORITY_NON_NONE,
    REFUSAL_BODY_DIGEST_MISMATCH,
    REFUSAL_EXACT_WITHOUT_DUAL_WITNESS,
    REFUSAL_FORBIDDEN_AUTHORITY_FIELD,
    REFUSAL_ID_MISMATCH,
    REFUSAL_MARKDOWN_CLAIM_INJECTION,
    REFUSAL_MODEL_VERDICT_UNTRUSTED,
    REFUSAL_OPEN_WITH_DUAL_WITNESS,
    REFUSAL_POSITIVE_TERMINAL_NEEDS_REPLAY,
    REFUSAL_PROSE_PROMPT_REFUSED,
    REFUSAL_REFUSAL_ERASURE,
    REFUSAL_VERIFIED_PROPOSAL_FORBIDDEN,
)

import importlib.abc
import importlib.machinery
import importlib.util
import sys
from types import ModuleType as _ModuleType
from typing import Any


class _DomainAliasLoader(importlib.abc.Loader):
    def __init__(self, target_fullname: str, is_pkg: bool = False) -> None:
        self.target_fullname = target_fullname
        self.is_pkg = is_pkg

    def create_module(self, spec: importlib.machinery.ModuleSpec) -> _ModuleType:
        target = importlib.import_module(self.target_fullname)
        if self.is_pkg and not hasattr(target, "__path__"):
            wrapper = _ModuleType(spec.name)
            wrapper.__dict__.update(target.__dict__)
            wrapper.__path__ = []
            sys.modules[spec.name] = wrapper
            return wrapper
        sys.modules[spec.name] = target
        return target

    def exec_module(self, module: _ModuleType) -> None:
        pass


class _DomainAliasFinder(importlib.abc.MetaPathFinder):
    _PREFIX = "omega_engine_pfp.domain."
    _MAPPING: dict[str, str] = {
        # symbol_game
        "decoding": "omega_engine_pfp.domain.bounded_contexts.symbol_game.decoding",
        "dual_witness": "omega_engine_pfp.domain.bounded_contexts.symbol_game.dual_witness",
        "prompt_artifact": "omega_engine_pfp.domain.bounded_contexts.symbol_game.prompt_artifact",
        "prompt_representations": "omega_engine_pfp.domain.bounded_contexts.symbol_game.prompt_representations",
        "prompts": "omega_engine_pfp.domain.bounded_contexts.symbol_game.prompts",
        "routing": "omega_engine_pfp.domain.bounded_contexts.symbol_game.routing",
        "sandbox": "omega_engine_pfp.domain.bounded_contexts.symbol_game.sandbox",
        "stages": "omega_engine_pfp.domain.bounded_contexts.symbol_game.stages",
        "task_families": "omega_engine_pfp.domain.bounded_contexts.symbol_game.task_families",
        # verification
        "bridge": "omega_engine_pfp.domain.bounded_contexts.verification.bridge",
        "contracts": "omega_engine_pfp.domain.bounded_contexts.verification.contracts",
        "lean_bridge": "omega_engine_pfp.domain.bounded_contexts.verification.lean_bridge",
        # mathematics
        "ast_cochain": "omega_engine_pfp.domain.bounded_contexts.mathematics.ast_cochain",
        "cochain": "omega_engine_pfp.domain.bounded_contexts.mathematics.cochain",
        "cohomology": "omega_engine_pfp.domain.bounded_contexts.mathematics.cohomology",
        "exact": "omega_engine_pfp.domain.bounded_contexts.mathematics.exact",
        "finite_gauge": "omega_engine_pfp.domain.bounded_contexts.mathematics.finite_gauge",
        "homology": "omega_engine_pfp.domain.bounded_contexts.mathematics.homology",
        "normal_forms": "omega_engine_pfp.domain.bounded_contexts.mathematics.normal_forms",
        "quantum": "omega_engine_pfp.domain.bounded_contexts.mathematics.quantum",
        "rewriting": "omega_engine_pfp.domain.bounded_contexts.mathematics.rewriting",
        "solvers": "omega_engine_pfp.domain.bounded_contexts.mathematics.solvers",
        "tower": "omega_engine_pfp.domain.bounded_contexts.mathematics.tower",
        # governance
        "documentation_integrity": "omega_engine_pfp.domain.bounded_contexts.governance.documentation_integrity",
        "fixtures": "omega_engine_pfp.domain.bounded_contexts.governance.fixtures",
        "immune": "omega_engine_pfp.domain.bounded_contexts.governance.immune",
        "mssn_research": "omega_engine_pfp.domain.bounded_contexts.governance.mssn_research",
        "type_register": "omega_engine_pfp.domain.bounded_contexts.governance.type_register",
        # specifications / shared_kernel
        "validation": "omega_engine_pfp.domain.specifications.validation",
        "types": "omega_engine_pfp.domain.shared_kernel.types",
    }

    def find_spec(
        self,
        fullname: str,
        path: Any,
        target: Any = None,
    ) -> importlib.machinery.ModuleSpec | None:
        if not fullname.startswith(self._PREFIX):
            return None
        subpath = fullname[len(self._PREFIX):]
        parts = subpath.split(".", 1)
        root = parts[0]
        if root not in self._MAPPING:
            return None
        target_root = self._MAPPING[root]

        try:
            target_root_spec = importlib.util.find_spec(target_root)
        except Exception:
            return None
        if target_root_spec is None:
            return None

        is_target_pkg = target_root_spec.submodule_search_locations is not None

        if len(parts) == 1:
            target_fullname = target_root
            is_pkg = True
            locations = list(target_root_spec.submodule_search_locations) if is_target_pkg else []
        else:
            if not is_target_pkg:
                target_fullname = target_root
                is_pkg = False
                locations = None
            else:
                target_fullname = target_root + "." + parts[1]
                try:
                    ts = importlib.util.find_spec(target_fullname)
                except Exception:
                    return None
                if ts is None:
                    return None
                is_pkg = ts.submodule_search_locations is not None
                locations = list(ts.submodule_search_locations) if is_pkg else None

        spec = importlib.machinery.ModuleSpec(
            name=fullname,
            loader=_DomainAliasLoader(target_fullname, is_pkg=is_pkg),
            is_package=is_pkg,
        )
        if locations is not None:
            spec.submodule_search_locations = locations
        return spec


if not any(isinstance(finder, _DomainAliasFinder) for finder in sys.meta_path):
    sys.meta_path.insert(0, _DomainAliasFinder())

# Downstream domain submodules are loaded defensively so that isolated imports of
# foundational primitives (e.g. domain.exceptions or domain.errors) succeed
# even when unbundled legacy facades or optional subpackages are encountered.
_DOWNSTREAM_MODULES: tuple[str, ...] = (
    ".validation",
    ".invariants",
    ".diff_parser",
    ".shared_kernel",
    ".shared_kernel.result",
    ".shared_kernel.canonical",
    ".value_objects",
    ".entities",
    ".events",
    ".packet_codec",
    ".models",
    ".evaluator",
    ".aggregates",
    ".aggregates.code_change_run_root",
    ".aggregates.llm_turn_run_root",
    ".aggregates.prompt_artifact",
    ".aggregates.research_run_root",
    ".aggregates.learning_policy",
)


def __getattr__(name):
    if name.startswith("_"):
        raise AttributeError(name)
    if name in _PFP_EXPORTS:
        module_path, attribute = _PFP_EXPORTS[name]
        value = getattr(importlib.import_module(module_path, __name__), attribute)
        globals()[name] = value
        return value
    for submodule in reversed(_DOWNSTREAM_MODULES):
        try:
            module = importlib.import_module(submodule, __name__)
        except ImportError:
            continue
        if hasattr(module, name) and (not hasattr(module, "__all__") or name in module.__all__):
            value = getattr(module, name)
            globals()[name] = value
            return value
    raise AttributeError(name)


__all__ = [
    # Core exception hierarchy
    "SymbolGameError",
    "SymbolGameValidationError",
    "InvalidStateError",
    "DomainRuleViolationError",
    "ContractViolationError",
    "InvariantViolationError",
    "EntityNotFoundError",
    "ConfigurationError",
    "ExecutionTimeoutError",
    "ResourceExhaustionError",
    # Domain exceptions
    "BudgetExhaustedError",
    "CanonicalizationError",
    "DigestFormatError",
    "DomainError",
    "DualWitnessRequiredError",
    "ForbiddenAuthorityError",
    "IllegalPathAccessError",
    "PacketSchemaError",
    "PayloadSizeLimitExceededError",
    "RefusalError",
    "SecurityPathViolationError",
    "SymbolGameDomainError",
    # Refusal and wire error constants
    "FORBIDDEN_WIRE_KEYS",
    "REFUSAL_ARRAY_NOT_SORTED",
    "REFUSAL_AUTHORITY_NON_NONE",
    "REFUSAL_BODY_DIGEST_MISMATCH",
    "REFUSAL_EXACT_WITHOUT_DUAL_WITNESS",
    "REFUSAL_FORBIDDEN_AUTHORITY_FIELD",
    "REFUSAL_ID_MISMATCH",
    "REFUSAL_MARKDOWN_CLAIM_INJECTION",
    "REFUSAL_MODEL_VERDICT_UNTRUSTED",
    "REFUSAL_OPEN_WITH_DUAL_WITNESS",
    "REFUSAL_POSITIVE_TERMINAL_NEEDS_REPLAY",
    "REFUSAL_PROSE_PROMPT_REFUSED",
    "REFUSAL_REFUSAL_ERASURE",
    "REFUSAL_VERIFIED_PROPOSAL_FORBIDDEN",
]

_PFP_EXPORTS = {
    "type_register": (".types", "type_register"),
    "Carrier": (".homology.carrier", "Carrier"),
    "Edge": (".homology.carrier", "Edge"),
    "ProtoSupport": (".homology.carrier", "ProtoSupport"),
    "StaticCellBounds": (".homology.carrier", "StaticCellBounds"),
    "BoundaryMatrix": (".homology.cochain", "BoundaryMatrix"),
    "Cochain": (".homology.cochain", "Cochain"),
    "DualCertificate": (".homology.cochain", "DualCertificate"),
    "IntegerChain": (".homology.cochain", "IntegerChain"),
    "IntegerMatrix": (".homology.cochain", "IntegerMatrix"),
    "SmithNormalFormResult": (".homology.cochain", "SmithNormalFormResult"),
    "CycleBalanceCandidate": (".homology.cycle_balance", "CycleBalanceCandidate"),
    "CycleBalanceProblem": (".homology.cycle_balance", "CycleBalanceProblem"),
    "CycleBalanceQuartet": (".homology.cycle_balance", "CycleBalanceQuartet"),
    "CycleBalanceReceipt": (".homology.cycle_balance", "CycleBalanceReceipt"),
    "CycleBalanceVerifier": (".homology.cycle_balance", "CycleBalanceVerifier"),
    "DDCTape": (".homology.ddc", "DDCTape"),
    "DDCStep": (".homology.ddc", "DDCStep"),
    "DifferencePrimitive": (".homology.ddc", "DifferencePrimitive"),
    "ContractAuditReceipt": (".contracts.contracts", "ContractAuditReceipt"),
    "ContractSpec": (".contracts.contracts", "ContractSpec"),
    "InvariantCheck": (".contracts.contracts", "InvariantCheck"),
    "Postcondition": (".contracts.contracts", "Postcondition"),
    "Precondition": (".contracts.contracts", "Precondition"),
    "ComparisonOperator": (".contracts.gate_types", "ComparisonOperator"),
    "EmpiricalGate": (".contracts.gate_types", "EmpiricalGate"),
    "GateRegister": (".contracts.gate_types", "GateRegister"),
    "Intergate": (".contracts.gate_types", "Intergate"),
    "PrimaryGate": (".contracts.gate_types", "PrimaryGate"),
    "GateReceipt": (".contracts.gates", "GateReceipt"),
    "GateSpec": (".contracts.gates", "GateSpec"),
    "GateVerdict": (".contracts.gates", "GateVerdict"),
    "WolandGateId": (".contracts.gates", "WolandGateId"),
    "SchemaCatalog": (".contracts.schemas", "SchemaCatalog"),
    "SchemaSpec": (".contracts.schemas", "SchemaSpec"),
    "SchemaValidationResult": (".contracts.schemas", "SchemaValidationResult"),
    "EnvelopeSchemaEntry": (".contracts.schema_register", "EnvelopeSchemaEntry"),
    "GrammarSchemaEntry": (".contracts.schema_register", "GrammarSchemaEntry"),
    "SchemaRegister": (".contracts.schema_register", "SchemaRegister"),
    "CheckResult": (".stages.demos", "CheckResult"),
    "DemoCatalog": (".stages.demos", "DemoCatalog"),
    "DemoRunReceipt": (".stages.demos", "DemoRunReceipt"),
    "DemoSpec": (".stages.demos", "DemoSpec"),
    "ModeCatalogEntry": (".stages.mode_catalog", "ModeCatalogEntry"),
    "ModeAuthorityEffect": (".stages.modes", "AuthorityEffect"),
    "ModeCluster": (".stages.modes", "ModeCluster"),
    "ModeFile": (".stages.modes", "ModeFile"),
    "ModesManifest": (".stages.modes", "ModesManifest"),
    "VerifierContract": (".stages.modes", "VerifierContract"),
    "StageAuthorityEffect": (".stages.stages", "AuthorityEffect"),
    "BaseStageResponse": (".stages.stages", "BaseStageResponse"),
    "ControllerStageRef": (".stages.stages", "ControllerStageRef"),
    "Executor": (".stages.stages", "Executor"),
    "InputContract": (".stages.stages", "InputContract"),
    "ResponseModel": (".stages.stages", "ResponseModel"),
    "Stage1Response": (".stages.stages", "Stage1Response"),
    "Stage2Response": (".stages.stages", "Stage2Response"),
    "Stage3Response": (".stages.stages", "Stage3Response"),
    "Stage4Response": (".stages.stages", "Stage4Response"),
    "Stage5Response": (".stages.stages", "Stage5Response"),
    "Stage6Response": (".stages.stages", "Stage6Response"),
    "Stage7Response": (".stages.stages", "Stage7Response"),
    "Stage8Response": (".stages.stages", "Stage8Response"),
    "StageController": (".stages.stages", "StageController"),
    "StageFile": (".stages.stages", "StageFile"),
    "StageName": (".stages.stages", "StageName"),
    "ChallengeReplay": (".stages.stages", "ChallengeReplay"),
    "ReplayOutcome": (".stages.stages", "ReplayOutcome"),
    "WitnessReplay": (".stages.stages", "WitnessReplay"),
    "PacketEnvelope": (".prompts.packets", "PacketEnvelope"),
    "PacketVerificationReceipt": (".prompts.packets", "PacketVerificationReceipt"),
    "sha256_canonical_hex": (".prompts.packets", "sha256_canonical_hex"),
    "PromptAssemblyError": (".prompts.prompts", "PromptAssemblyError"),
    "PromptPacket": (".prompts.prompts", "PromptPacket"),
    "PromptSlot": (".prompts.prompts", "PromptSlot"),
    "PromptTemplate": (".prompts.prompts", "PromptTemplate"),
    "ExpansionNode": (".rewriting.prompt_containment", "ExpansionNode"),
    "MutationKind": (".rewriting.prompt_containment", "MutationKind"),
    "PipelineStage": (".rewriting.prompt_containment", "PipelineStage"),
    "Binding": (".rewriting.rewrites", "Binding"),
    "Boundary": (".rewriting.rewrites", "Boundary"),
    "ComparisonTrial": (".rewriting.rewrites", "ComparisonTrial"),
    "RewriteReceipt": (".rewriting.rewrites", "RewriteReceipt"),
    "RewriteRequest": (".rewriting.rewrites", "RewriteRequest"),
    "Segment": (".rewriting.rewrites", "Segment"),
    "TrialObservation": (".rewriting.rewrites", "TrialObservation"),
    "parse_boundary": (".rewriting.rewrites", "parse_boundary"),
    "BoundaryWire": (".rewriting.rewriting_types", "BoundaryWire"),
    "ByteSpan": (".rewriting.rewriting_types", "ByteSpan"),
    "CompilationReceipt": (".rewriting.rewriting_types", "CompilationReceipt"),
    "RewritingBase": (".rewriting.rewriting_types", "RewritingBase"),
    "SpanPartition": (".rewriting.rewriting_types", "SpanPartition"),
    "SpanRole": (".rewriting.rewriting_types", "SpanRole"),
    "AppTerm": (".rewriting.wires", "AppTerm"),
    "AtomTerm": (".rewriting.wires", "AtomTerm"),
    "SyntaxProfile": (".rewriting.wires", "SyntaxProfile"),
    "TokenLegend": (".rewriting.wires", "TokenLegend"),
    "VoidTerm": (".rewriting.wires", "VoidTerm"),
    "WireCodec": (".rewriting.wires", "WireCodec"),
    "WirePacket": (".rewriting.wires", "WirePacket"),
    "WireTerm": (".rewriting.wires", "WireTerm"),
    "WireTermKind": (".rewriting.wires", "WireTermKind"),
    "PfpDemoCatalogPort": (".ports", "PfpDemoCatalogPort"),
    "PfpDemoRunnerPort": (".ports", "PfpDemoRunnerPort"),
    "PfpGateEvaluatorPort": (".ports", "PfpGateEvaluatorPort"),
    "PfpJudgeAuditPort": (".ports", "PfpJudgeAuditPort"),
    "PfpLlmProviderPort": (".ports", "PfpLlmProviderPort"),
    "PfpSolverPort": (".ports", "PfpSolverPort"),
    "PfpStoragePort": (".ports", "PfpStoragePort"),
    "EvaluationVerdict": (".shared_kernel.result", "EvaluationVerdict"),
    "GenesisCycleVerdict": (".shared_kernel.result", "GenesisCycleVerdict"),
    "collect_results": (".shared_kernel.result", "collect_results"),
    "refuse_if": (".shared_kernel.result", "refuse_if"),
    "NFClassification": (".normal_forms", "NFClassification"),
    "NFIdentity": (".normal_forms", "NFIdentity"),
    "NFPurpose": (".normal_forms", "NFPurpose"),
    "NormalFormContract": (".normal_forms", "NormalFormContract"),
    "NormalFormVerificationReceipt": (".normal_forms", "NormalFormVerificationReceipt"),
    "ProofObligation": (".normal_forms", "ProofObligation"),
    "AggregateRoot": (".aggregates.base", "AggregateRoot"),
    "CycleBalanceQuartetAggregate": (
        ".aggregates.cycle_balance_aggregate",
        "CycleBalanceQuartetAggregate",
    ),
    "SpanPartition": (".value_objects.span_partition", "SpanPartition"),
    "SpanPartitionAggregate": (".aggregates.rewriting_aggregate", "SpanPartitionAggregate"),
    "CandidateEntity": (".entities.cycle_balance", "CandidateEntity"),
    "Entity": (".entities.base", "Entity"),
    "ProblemEntity": (".entities.cycle_balance", "ProblemEntity"),
    "ReceiptEntity": (".entities.cycle_balance", "ReceiptEntity"),
    "VerifierEntity": (".entities.cycle_balance", "VerifierEntity"),
    "ActiveObstructionVO": (".value_objects.cycle_balance", "ActiveObstructionVO"),
    "ArithmeticDomainVO": (".value_objects.taxonomy", "ArithmeticDomainVO"),
    "BoundaryMatricesVO": (".value_objects.cycle_balance", "BoundaryMatricesVO"),
    "BoundedTemperature": (".value_objects.numerics", "BoundedTemperature"),
    "ByteSpanVO": (".value_objects.topology", "ByteSpanVO"),
    "CarrierEdgeVO": (".value_objects.cycle_balance", "CarrierEdgeVO"),
    "CarrierFaceVO": (".value_objects.cycle_balance", "CarrierFaceVO"),
    "CarrierVO": (".value_objects.cycle_balance", "CarrierVO"),
    "CaseId": (".value_objects.identifiers", "CaseId"),
    "CheckerIdVO": (".value_objects.identifiers", "CheckerIdVO"),
    "ClaimHygieneVO": (".value_objects.cycle_balance", "ClaimHygieneVO"),
    "ClaimedMoveVO": (".value_objects.taxonomy", "ClaimedMoveVO"),
    "DifficultyRung": (".value_objects.numerics", "DifficultyRung"),
    "EdgeVO": (".value_objects.topology", "EdgeVO"),
    "EvaluationStatusVO": (".value_objects.taxonomy", "EvaluationStatusVO"),
    "ExecutionModeVO": (".value_objects.taxonomy", "ExecutionModeVO"),
    "MatrixShape": (".value_objects.topology", "MatrixShape"),
    "MicroUsdSpend": (".value_objects.numerics", "MicroUsdSpend"),
    "NormalFormId": (".value_objects.identifiers", "NormalFormId"),
    "PilotId": (".value_objects.identifiers", "PilotId"),
    "ProblemId": (".value_objects.identifiers", "ProblemId"),
    "PromptId": (".value_objects.identifiers", "PromptId"),
    "RequestId": (".value_objects.identifiers", "RequestId"),
    "Sha256Digest": (".value_objects.identifiers", "Sha256Digest"),
    "SpanRoleVO": (".value_objects.taxonomy", "SpanRoleVO"),
    "StageNumber": (".value_objects.numerics", "StageNumber"),
    "StaticCellBoundsVO": (".value_objects.cycle_balance", "StaticCellBoundsVO"),
    "StratumLevel": (".value_objects.numerics", "StratumLevel"),
    "TaskFamilyVO": (".value_objects.taxonomy", "TaskFamilyVO"),
    "TrialStatusVO": (".value_objects.taxonomy", "TrialStatusVO"),
    "ValueObject": (".value_objects.base", "ValueObject"),
    "VerificationRuleVO": (".value_objects.taxonomy", "VerificationRuleVO"),
    "VerificationStatusVO": (".value_objects.taxonomy", "VerificationStatusVO"),
    "VerifierId": (".value_objects.identifiers", "VerifierId"),
    "VertexId": (".value_objects.topology", "VertexId"),
    "ActualTestOutcome": (".types", "ActualTestOutcome"),
    "AntibodySlot": (".types", "AntibodySlot"),
    "AntipatternSlot": (".types", "AntipatternSlot"),
    "ArmTemplate": (".types", "ArmTemplate"),
    "CheckerId": (".types", "CheckerId"),
    "CodebookSlotModel": (".types", "CodebookSlotModel"),
    "CohomologyDefectClass": (".types", "CohomologyDefectClass"),
    "ComparisonAggregates": (".types", "ComparisonAggregates"),
    "ComparisonRatios": (".types", "ComparisonRatios"),
    "ConstraintType": (".types", "ConstraintType"),
    "EvaluationReport": (".types", "EvaluationReport"),
    "EvaluationStatus": (".types", "EvaluationStatus"),
    "ExecutionMode": (".types", "ExecutionMode"),
    "ExecutionReceipt": (".types", "ExecutionReceipt"),
    "ExpectedOutcome": (".types", "ExpectedOutcome"),
    "ExpectedTestOutcome": (".types", "ExpectedTestOutcome"),
    "FloatingPointRisk": (".types", "FloatingPointRisk"),
    "GuidanceSlot": (".types", "GuidanceSlot"),
    "HelpfulPatternSlot": (".types", "HelpfulPatternSlot"),
    "InputTypingModel": (".types", "InputTypingModel"),
    "MagmaAssociativityType": (".types", "MagmaAssociativityType"),
    "MissingPremise": (".types", "MissingPremise"),
    "ModelClass": (".types", "ModelClass"),
    "NegativeMutationFixture": (".types", "NegativeMutationFixture"),
    "Operatorizability": (".types", "Operatorizability"),
    "PStarPrompt": (".types", "PStarPrompt"),
    "PilotComparisonResults": (".types", "PilotComparisonResults"),
    "PilotCoordinates": (".types", "PilotCoordinates"),
    "PilotHostGate": (".types", "PilotHostGate"),
    "PilotIngress": (".types", "PilotIngress"),
    "PilotResponse": (".types", "PilotResponse"),
    "PilotSpec": (".types", "PilotSpec"),
    "ProcessIntegrityPayload": (".types", "ProcessIntegrityPayload"),
    "PromptLineageSlot": (".types", "PromptLineageSlot"),
    "PromptResponsePayload": (".types", "PromptResponsePayload"),
    "PfpUniversalPromptTemplate": (".types", "PromptTemplate"),
    "RepresentationRewrite": (".types", "RepresentationRewrite"),
    "ResponseSectionPayload": (".types", "ResponseSectionPayload"),
    "ResponseSummaryPayload": (".types", "ResponseSummaryPayload"),
    "RewriteMetadataModel": (".types", "RewriteMetadataModel"),
    "RewriteTestCase": (".types", "RewriteTestCase"),
    "RewriteTestItem": (".types", "RewriteTestItem"),
    "RewriteTestPlan": (".types", "RewriteTestPlan"),
    "RuleSlot": (".types", "RuleSlot"),
    "RuntimeAction": (".types", "RuntimeAction"),
    "SanitizationReport": (".types", "SanitizationReport"),
    "SeedPrompt": (".types", "SeedPrompt"),
    "StructureDeltaMetric": (".types", "StructureDeltaMetric"),
    "SystemPromptManifest": (".types", "SystemPromptManifest"),
    "TaskFamily": (".types", "TaskFamily"),
    "TaskModeFidelity": (".types", "TaskModeFidelity"),
    "TestComparisonEntry": (".types", "TestComparisonEntry"),
    "TestKindAggregate": (".types", "TestKindAggregate"),
    "TestMetrics": (".types", "TestMetrics"),
    "TestPlanCounts": (".types", "TestPlanCounts"),
    "TestPlanExpectedOutcome": (".types", "TestPlanExpectedOutcome"),
    "TestPlanSeedRef": (".types", "TestPlanSeedRef"),
    "TestPlanTemplateRef": (".types", "TestPlanTemplateRef"),
    "TestSpec": (".types", "TestSpec"),
    "TrialStatus": (".types", "TrialStatus"),
    "VariableIdentifierPermutation": (".types", "VariableIdentifierPermutation"),
    "TypeRegister": (".types.type_register", "TypeRegister"),
}
__all__ = list(dict.fromkeys([*__all__, *_PFP_EXPORTS]))
